import Lean

/-!
# Witness.Weaken

`weaken% X h`: the statement of theorem `X` with hypothesis `h` removed.
-/

namespace WQ.Witness

open Lean Elab Term Meta

syntax (name := weakenStx) "weaken% " ident (ident <|> num) : term

@[term_elab weakenStx] def elabWeaken : TermElab := fun stx _ => do
  let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let ty ← inferType (← mkConstWithFreshMVarLevels c)
  forallTelescope ty fun xs body => do
    let lbl := stx[2]
    let idx? ← match lbl.isNatLit? with
      | some k => pure (if 0 < k && k ≤ xs.size then some (k - 1) else none)
      | none => do
        let mut r := none
        for j in [0:xs.size] do
          if (← xs[j]!.fvarId!.getUserName) == lbl.getId then
            r := some j
            break
        pure r
    let some i := idx? | throwErrorAt lbl "{c} has no binder {lbl}"
    let h := xs[i]!
    unless ← isProp (← inferType h) do throwErrorAt lbl "binder {lbl} of {c} is not a hypothesis"
    let rest := xs.toList.drop (i + 1)
    for y in rest do
      if (← inferType y).containsFVar h.fvarId! then
        throwErrorAt lbl "a later binder of {c} depends on {lbl}"
    if body.containsFVar h.fvarId! then throwErrorAt lbl "the conclusion of {c} depends on {lbl}"
    mkForallFVars (xs.toList.take i ++ rest).toArray body

end WQ.Witness
