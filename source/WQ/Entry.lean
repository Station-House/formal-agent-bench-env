/-!
# Entry

Weighted observations, some from trusted sources (`good`) and some not (`bad`).
-/

namespace WQ

/-- One weighted observation: the source it came from, its weight and its value. -/
structure Entry where
  /-- the source that reported it -/
  src : Nat
  /-- its weight -/
  w : Nat
  /-- its value -/
  v : Int
deriving Repr, DecidableEq

/-- Total weight. -/
def mass : List Entry → Nat
  | [] => 0
  | e :: l => e.w + mass l

/-- Weight of the entries whose value is at most `t`. -/
def massLe (t : Int) : List Entry → Nat
  | [] => 0
  | e :: l => (if e.v ≤ t then e.w else 0) + massLe t l

/-- The entries' values, in order. -/
def values (l : List Entry) : List Int := l.map Entry.v

/-- The entries from sources that `ok` accepts. -/
def good (ok : Nat → Bool) (xs : List Entry) : List Entry := xs.filter (fun e => ok e.src)

/-- The entries from the other sources. -/
def bad (ok : Nat → Bool) (xs : List Entry) : List Entry := xs.filter (fun e => !ok e.src)

theorem massLe_le_mass (t : Int) (l : List Entry) : massLe t l ≤ mass l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih => simp only [massLe, mass]; split <;> omega

theorem massLe_mono {t t' : Int} (h : t ≤ t') (l : List Entry) : massLe t l ≤ massLe t' l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    simp only [massLe]
    split
    · next h1 => simp only [Int.le_trans h1 h, ↓reduceIte]; omega
    · split <;> omega

theorem massLe_eq_mass_of_all_le {t : Int} {l : List Entry} (h : ∀ e ∈ l, e.v ≤ t) :
    massLe t l = mass l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hb : e.v ≤ t := h e (List.mem_cons_self ..)
    simp only [massLe, mass, hb, ↓reduceIte]
    rw [ih (fun e' hb' => h e' (List.mem_cons_of_mem _ hb'))]

theorem massLe_eq_zero_of_all_gt {t : Int} {l : List Entry} (h : ∀ e ∈ l, t < e.v) :
    massLe t l = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hb : ¬ e.v ≤ t := Int.not_le.mpr (h e (List.mem_cons_self ..))
    simp only [massLe, hb, ↓reduceIte]
    rw [ih (fun e' hb' => h e' (List.mem_cons_of_mem _ hb'))]

theorem massLe_eq_of_gap {c t : Int} {l : List Entry} (hct : c ≤ t)
    (h : ∀ e ∈ l, e.v ≤ t → e.v ≤ c) : massLe t l = massLe c l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih' := ih (fun e' hb' => h e' (List.mem_cons_of_mem _ hb'))
    have hb := h e (List.mem_cons_self ..)
    simp only [massLe]
    if h1 : e.v ≤ t then
      have h2 : e.v ≤ c := hb h1
      simp only [h1, h2, ↓reduceIte, ih']
    else
      have h2 : ¬ e.v ≤ c := fun h2 => h1 (Int.le_trans h2 hct)
      simp only [h1, h2, ↓reduceIte, ih']

theorem exists_le_of_massLe_pos {t : Int} {l : List Entry} (h : 0 < massLe t l) :
    ∃ e ∈ l, e.v ≤ t := by
  induction l with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons e l ih =>
    simp only [massLe] at h
    if hb : e.v ≤ t then
      exact ⟨e, List.mem_cons_self .., hb⟩
    else
      simp only [hb, ↓reduceIte] at h
      obtain ⟨e', hb', h'⟩ := ih (by omega)
      exact ⟨e', List.mem_cons_of_mem _ hb', h'⟩

theorem mass_split (ok : Nat → Bool) (xs : List Entry) :
    mass xs = mass (good ok xs) + mass (bad ok xs) := by
  induction xs with
  | nil => rfl
  | cons e l ih =>
    simp only [good, bad] at ih ⊢
    cases hb : ok e.src <;> simp [hb, mass] <;> omega

theorem massLe_split (t : Int) (ok : Nat → Bool) (xs : List Entry) :
    massLe t xs = massLe t (good ok xs) + massLe t (bad ok xs) := by
  induction xs with
  | nil => rfl
  | cons e l ih =>
    simp only [good, bad] at ih ⊢
    cases hb : ok e.src <;> simp [hb, massLe] <;> omega

theorem mem_values {c : Int} {l : List Entry} : c ∈ values l ↔ ∃ e ∈ l, e.v = c := by
  simp only [values, List.mem_map]

theorem values_good_sub {ok : Nat → Bool} {xs : List Entry} {c : Int}
    (h : c ∈ values (good ok xs)) : c ∈ values xs := by
  obtain ⟨e, hb, rfl⟩ := mem_values.mp h
  exact mem_values.mpr ⟨e, (List.mem_filter.mp hb).1, rfl⟩

theorem mass_perm {l l' : List Entry} (h : l.Perm l') : mass l = mass l' := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [mass, ih]
  | swap a e l => simp only [mass]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem massLe_perm (t : Int) {l l' : List Entry} (h : l.Perm l') : massLe t l = massLe t l' := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [massLe, ih]
  | swap a e l => simp only [massLe]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem mem_values_perm {l l' : List Entry} (h : l.Perm l') {c : Int} :
    c ∈ values l ↔ c ∈ values l' :=
  (h.map Entry.v).mem_iff

theorem mass_raise (l₁ l₂ : List Entry) (e : Entry) (v' : Int) :
    mass (l₁ ++ { e with v := v' } :: l₂) = mass (l₁ ++ e :: l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, mass, ih]

theorem massLe_raise (t : Int) (l₁ l₂ : List Entry) (e : Entry) {v' : Int} (hv : e.v ≤ v') :
    massLe t (l₁ ++ { e with v := v' } :: l₂) ≤ massLe t (l₁ ++ e :: l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, massLe]
    if h : v' ≤ t then
      have h' : e.v ≤ t := Int.le_trans hv h
      simp only [h, h', ↓reduceIte]; exact Nat.le_refl _
    else
      simp only [h, ↓reduceIte]; omega
  | cons a l ih => simp only [List.cons_append, massLe]; omega

end WQ
