import Lean
open Lean

/-!
The trusted half of the grader's second stage.

  FormalAgentBench.main [SYSROOT, BASE_DIR, SUBMISSION.json, TARGET, WHITELIST]

It never reads a submitted object file and never elaborates submission text. Its input is the
JSON that Export.lean wrote, which it treats as hostile: every name, level and expression is
rebuilt here with ordinary constructors (so hashes and cached flags are Lean's own), every
reference must point backwards, and the result is sent to the kernel on top of the pinned
environment. Then it asks the kernel whether `answer` has the pinned type, and walks the axioms
`answer` rests on. An axiom counts as allowed only if it is on the whitelist and comes from the
pinned environment: an axiom the submission declares is never allowed, whatever its name.

TARGET is `FormalAgentBench.pinned`, `FormalAgentBench.pinnedNeg`, or `-` (no target: check every declaration).
WHITELIST is a comma-separated list of axiom names.
Prints exactly one JSON line: {"ok":true,"axioms":[..]} or {"ok":false,"code":..,"msg":..}.

The data format and its decoder are adapted from the `lean_common` checker in
PrimeIntellect-ai/prime-envs (packages/lean_common/image/checker/ProofData.lean, Apache-2.0).
-/

namespace FormalAgentBench

def maxNodes : Nat := 2000000
def maxBytes : Nat := 64 * 1024 * 1024

/-! ## Decoding the exported submission -/
namespace Data

def name (j : Json) : Except String Name := do
  let parts ← j.getArr?
  if parts.size > 256 then throw "a name has too many components"
  parts.foldlM (init := Name.anonymous) fun n part => do
    match part with
    | .str s => return .str n s
    | _ => return .num n (← part.getNat?)

def names (j : Json) : Except String (List Name) := do
  (← j.getArr?).toList.mapM name

def node {α : Type} (xs : Array α) (j : Json) : Except String α := do
  let i ← j.getNat?
  match xs[i]? with
  | some x => return x
  | none => throw "a node refers to one that is not before it"

def field (j : Json) (key : String) : Except String Json := j.getObjVal? key
def nat (j : Json) (key : String) : Except String Nat := do (← field j key).getNat?
def flag (j : Json) (key : String) : Except String Bool := do (← field j key).getBool?

def level (levels : Array Level) (j : Json) : Except String Level := do
  match (← j.getArr?).toList with
  | [.str "zero"] => return .zero
  | [.str "succ", a] => return .succ (← node levels a)
  | [.str "max", a, b] => return .max (← node levels a) (← node levels b)
  | [.str "imax", a, b] => return .imax (← node levels a) (← node levels b)
  | [.str "param", n] => return .param (← name n)
  | _ => throw "invalid universe level"

def binder (j : Json) : Except String BinderInfo := do
  match ← j.getNat? with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "invalid binder kind"

def expr (levels : Array Level) (exprs : Array Expr) (j : Json) : Except String Expr := do
  match (← j.getArr?).toList with
  | [.str "sort", l] => return .sort (← node levels l)
  | [.str "const", n, ls] =>
    return .const (← name n) (← (← ls.getArr?).toList.mapM (node levels))
  | [.str "app", f, a] => return .app (← node exprs f) (← node exprs a)
  | [.str "lam", n, t, b, bi] =>
    return .lam (← name n) (← node exprs t) (← node exprs b) (← binder bi)
  | [.str "forall", n, t, b, bi] =>
    return .forallE (← name n) (← node exprs t) (← node exprs b) (← binder bi)
  | [.str "let", n, t, v, b, nd] =>
    return .letE (← name n) (← node exprs t) (← node exprs v) (← node exprs b) (← nd.getBool?)
  | [.str "proj", n, i, b] => return .proj (← name n) (← i.getNat?) (← node exprs b)
  | [.str "bvar", i] => return .bvar (← i.getNat?)
  | [.str "nat", n] => return .lit (.natVal (← n.getNat?))
  | [.str "str", s] => return .lit (.strVal (← s.getStr?))
  | _ => throw "invalid expression"

def hints (j : Json) : Except String ReducibilityHints := do
  match (← j.getArr?).toList with
  | [.str "abbrev"] => return .abbrev
  | [.str "opaque"] => return .opaque
  | [.str "regular", h] =>
    let h ← h.getNat?
    if h >= 2^32 then throw "invalid reducibility height"
    return .regular h.toUInt32
  | _ => throw "invalid reducibility hints"

def safety (j : Json) : Except String DefinitionSafety := do
  match ← j.getStr? with
  | "safe" => return .safe
  | "unsafe" => return .unsafe
  | "partial" => return .partial
  | _ => throw "invalid definition safety"

def constant (exprs : Array Expr) (j : Json) : Except String ConstantInfo := do
  let base : ConstantVal := {
    name := ← name (← field j "name")
    levelParams := ← names (← field j "params")
    type := ← node exprs (← field j "type") }
  match ← (← field j "kind").getStr? with
  | "axiom" => return .axiomInfo { toConstantVal := base, isUnsafe := ← flag j "unsafe" }
  | "def" => return .defnInfo {
      toConstantVal := base, value := ← node exprs (← field j "value")
      hints := ← hints (← field j "hints"), safety := ← safety (← field j "safety")
      all := ← names (← field j "all") }
  | "theorem" => return .thmInfo {
      toConstantVal := base, value := ← node exprs (← field j "value")
      all := ← names (← field j "all") }
  | "opaque" => return .opaqueInfo {
      toConstantVal := base, value := ← node exprs (← field j "value")
      isUnsafe := ← flag j "unsafe", all := ← names (← field j "all") }
  | "inductive" => return .inductInfo {
      toConstantVal := base, numParams := ← nat j "numParams", numIndices := ← nat j "numIndices"
      all := ← names (← field j "all"), ctors := ← names (← field j "ctors")
      numNested := ← nat j "numNested", isRec := ← flag j "recursive"
      isUnsafe := ← flag j "unsafe", isReflexive := ← flag j "reflexive" }
  | "constructor" => return .ctorInfo {
      toConstantVal := base, induct := ← name (← field j "induct"), cidx := ← nat j "index"
      numParams := ← nat j "numParams", numFields := ← nat j "numFields"
      isUnsafe := ← flag j "unsafe" }
  | "recursor" =>
    let rules ← (← (← field j "rules").getArr?).toList.mapM fun r => do
      return ({ ctor := ← name (← field r "ctor"), nfields := ← nat r "numFields"
                rhs := ← node exprs (← field r "rhs") } : RecursorRule)
    return .recInfo {
      toConstantVal := base, all := ← names (← field j "all"), numParams := ← nat j "numParams"
      numIndices := ← nat j "numIndices", numMotives := ← nat j "numMotives"
      numMinors := ← nat j "numMinors", rules, k := ← flag j "k", isUnsafe := ← flag j "unsafe" }
  | _ => throw "invalid declaration kind"

structure Module where
  imports : Array Name
  constants : Array ConstantInfo

def decode (j : Json) : Except String Module := do
  unless (← nat j "version") == 1 do throw "unsupported data version"
  let imports ← (← (← field j "imports").getArr?).mapM name
  let rawLevels ← (← field j "levels").getArr?
  let rawExprs ← (← field j "exprs").getArr?
  let rawConstants ← (← field j "constants").getArr?
  if rawLevels.size + rawExprs.size + rawConstants.size > maxNodes then
    throw "too many nodes"
  let levels ← rawLevels.foldlM (init := #[]) fun acc node => do
    return acc.push (← level acc node)
  let exprs ← rawExprs.foldlM (init := #[]) fun acc node => do
    return acc.push (← expr levels acc node)
  let constants ← rawConstants.mapM (constant exprs)
  let mut seen : NameSet := {}
  for ci in constants do
    if seen.contains ci.name then throw s!"it declares {ci.name} twice"
    seen := seen.insert ci.name
  return { imports, constants }

end Data

/-! ## Checking -/

def out (j : Json) : IO UInt32 := do
  IO.println j.compress
  return 0

def fail (code msg : String) (axioms : Array Name := #[]) : IO UInt32 :=
  out (Json.mkObj [("ok", false), ("code", code), ("msg", (msg.take 2000).toString),
                   ("axioms", toJson (axioms.map toString))])

/-- Every constant a declaration mentions, with the other members of an inductive family. -/
def usedConstants (ci : ConstantInfo) : Array Name :=
  let exprs : Array Expr := match ci with
    | .defnInfo v => #[v.type, v.value]
    | .thmInfo v => #[v.type, v.value]
    | .opaqueInfo v => #[v.type, v.value]
    | .recInfo v => #[v.type] ++ (v.rules.map RecursorRule.rhs).toArray
    | ci => #[ci.type]
  let base : Array Name := exprs.foldl (fun acc e => acc ++ Expr.getUsedConstants e) #[]
  match ci with
  | .inductInfo v => base ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => base.push v.induct
  | .recInfo v => base ++ v.all.toArray
  | _ => base

/-- The axioms reachable from `roots` in the environment the kernel built, and the constants
reached that the environment doesn't have (none, after a successful replay). -/
partial def axiomsOf (env : Kernel.Environment) (roots : Array Name) :
    Array Name × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut axioms : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut stack := roots
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => missing := missing.push c
    | some ci =>
      if let .axiomInfo _ := ci then axioms := axioms.push c
      stack := stack ++ usedConstants ci
  return (axioms.qsort Name.lt, missing.qsort Name.lt)

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n part => .str n part) .anonymous

def run (sysroot baseDir jsonPath target : String) (whitelist : Array Name) : IO UInt32 := do
  initSearchPath sysroot [baseDir]
  let env ← importModules #[{ module := `Pinned }] {} (trustLevel := 0)
  if (← System.FilePath.metadata jsonPath).byteSize.toNat > maxBytes then
    return ← fail "F12" "the compiled submission is too large"
  let mod ← match (Json.parse (← IO.FS.readFile jsonPath)).bind Data.decode with
    | .ok mod => pure mod
    | .error e => return ← fail "F12" s!"the compiled submission is not well-formed: {e}"
  for imp in mod.imports do
    unless imp == `Init || imp == `Pinned do
      return ← fail "F12" s!"submission imports {imp}"
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for ci in mod.constants do
    if ci.name.getRoot == `FormalAgentBench then
      return ← fail "F12" s!"submission declares {ci.name} in the grader's namespace"
    if env.contains ci.name then
      return ← fail "F12" s!"submission redeclares {ci.name}"
    consts := consts.insert ci.name ci
  -- An inductive family must be complete, so the replay finds every member it looks up.
  for ci in mod.constants do
    if let .inductInfo v := ci then
      for n in v.all do
        unless (consts[n]?.map (· matches .inductInfo _)).getD false do
          return ← fail "F12" s!"inductive {ci.name} names {n}, which is not an inductive type here"
      for n in v.ctors do
        unless (consts[n]?.map (· matches .ctorInfo _)).getD false do
          return ← fail "F12" s!"inductive {ci.name} names {n}, which is not a constructor here"
  let kenv ← try
      env.toKernelEnv.replay consts
    catch e =>
      return ← fail "F10" s!"kernel rejected the submission: {e}"
  let mut kenv := kenv
  -- The replay leaves out what the kernel never sees: unsafe and partial constants, such as the
  -- compiler's `_unsafe_rec` copy of a recursive definition. They are not in `kenv`, and no
  -- constant that is can mention them, so they are not roots of the axiom walk either.
  let mut roots := (mod.constants.filter fun ci => !ci.isUnsafe && !ci.isPartial).map (·.name)
  if target != "-" then
    match kenv.find? `answer with
    | none => return ← fail "F12" "the submission defines no checked constant named `answer`"
    | some ci =>
      unless ci.levelParams.isEmpty do
        return ← fail "F4" "`answer` is universe-polymorphic; the pinned statement is not"
    let decl := Declaration.thmDecl
      { name := `FormalAgentBench.check, levelParams := [], type := mkConst (parseName target),
        value := mkConst `answer }
    match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
    | .error _ => return ← fail "F4" "the type of `answer` is not the pinned statement"
    | .ok k => kenv := k
    roots := #[`FormalAgentBench.check]
  let (axioms, missing) := axiomsOf kenv roots
  let own := axioms.filter consts.contains
  let foreign := axioms.filter fun a => !consts.contains a && !whitelist.contains a
  unless own.isEmpty && foreign.isEmpty && missing.isEmpty do
    let parts := (own.map fun a => s!"{a} (declared by the submission)") ++ foreign.map toString
      ++ missing.map fun a => s!"{a} (not in the environment)"
    return ← fail "F3" ("The proof rests on axioms outside the whitelist: "
      ++ ", ".intercalate parts.toList
      ++ ". (`sorryAx` is a `sorry`; `Lean.ofReduceBool` is `native_decide`.)") axioms
  out (Json.mkObj [("ok", true), ("axioms", toJson (axioms.map toString))])

def main (args : List String) : IO UInt32 := do
  match args with
  | [sysroot, baseDir, json, target, whitelist] =>
    unless target == "FormalAgentBench.pinned" || target == "FormalAgentBench.pinnedNeg" || target == "-" do
      return ← fail "F9" "bad target"
    let names := (whitelist.splitOn ",").filter (· != "") |>.map parseName
    try run sysroot baseDir json target names.toArray
    catch e => fail "F9" s!"checker error: {e}"
  | _ => fail "F9" "usage: Checker SYSROOT BASE_DIR SUBMISSION.json TARGET WHITELIST"

end FormalAgentBench
