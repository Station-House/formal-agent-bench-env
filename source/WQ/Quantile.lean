import WQ.MinMax
import WQ.Entry

/-!
# Quantile

The weighted lower quantile and median of a list of weighted observations.
-/

namespace WQ

/-- Candidates for the `num/den` weighted lower quantile: the values `c` of entries of `l` with
`num * mass l ≤ den * massLe c l` (when `den > 0`: at least a `num/den` fraction of the total
weight at or below `c`). -/
def qcands (num den : Nat) (l : List Entry) : List Int :=
  (values l).filter (fun c => num * mass l ≤ den * massLe c l)

/-- The weighted lower quantile at `num/den`: the smallest candidate, if there is one. -/
def quantile (num den : Nat) (l : List Entry) : Option Int :=
  (qcands num den l).min?

/-- The weighted lower median. -/
def median (l : List Entry) : Option Int := quantile 1 2 l

theorem quantile_eq_some_iff {num den : Nat} {l : List Entry} {q : Int} :
    quantile num den l = some q ↔
      (q ∈ values l ∧ num * mass l ≤ den * massLe q l) ∧
      ∀ c ∈ values l, num * mass l ≤ den * massLe c l → q ≤ c := by
  simp only [quantile, qcands, WQ.min?_eq_some_iff, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun c hc hc' => h2 c ⟨hc, hc'⟩⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, fun c ⟨hc, hc'⟩ => h2 c hc hc'⟩

theorem quantile_cand {num den : Nat} {l : List Entry} {q : Int}
    (hq : quantile num den l = some q) : num * mass l ≤ den * massLe q l :=
  (quantile_eq_some_iff.mp hq).1.2

theorem quantile_mem {num den : Nat} {l : List Entry} {q : Int}
    (hq : quantile num den l = some q) : q ∈ values l :=
  (quantile_eq_some_iff.mp hq).1.1

theorem quantile_le {num den : Nat} {l : List Entry} {q c : Int}
    (hq : quantile num den l = some q) (hc : c ∈ values l)
    (hcand : num * mass l ≤ den * massLe c l) : q ≤ c :=
  (quantile_eq_some_iff.mp hq).2 c hc hcand

theorem lt_of_lt_quantile {num den : Nat} {l : List Entry} {q t : Int}
    (hq : quantile num den l = some q) (hpos : 0 < num * mass l) (ht : t < q) :
    den * massLe t l < num * mass l := by
  refine Nat.lt_of_not_le (fun hcand => ?_)
  have hwpos : 0 < massLe t l := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, Nat.mul_zero] at hcand; omega
  obtain ⟨b0, hb0, hb0t⟩ := exists_le_of_massLe_pos hwpos
  let L := (values l).filter (fun x => decide (x ≤ t))
  have hb0L : b0.v ∈ L :=
    List.mem_filter.mpr ⟨mem_values.mpr ⟨b0, hb0, rfl⟩, decide_eq_true hb0t⟩
  obtain ⟨c, hcL, hcmax⟩ := exists_max hb0L
  have ⟨hcs, hct⟩ := List.mem_filter.mp hcL
  have hct : c ≤ t := of_decide_eq_true hct
  have hgap : massLe t l = massLe c l := massLe_eq_of_gap hct (fun e hb hbt =>
    hcmax e.v (List.mem_filter.mpr ⟨mem_values.mpr ⟨e, hb, rfl⟩, decide_eq_true hbt⟩))
  have hqc : q ≤ c := quantile_le hq hcs (hgap ▸ hcand)
  omega

theorem quantile_isSome {num den : Nat} {l : List Entry} (hl : l ≠ []) (hnd : num ≤ den) :
    (quantile num den l).isSome := by
  obtain ⟨e, hb⟩ := List.exists_mem_of_ne_nil l hl
  obtain ⟨M, hMs, hMmax⟩ := exists_max (mem_values.mpr ⟨e, hb, rfl⟩)
  have hall : massLe M l = mass l := massLe_eq_mass_of_all_le (fun e hb =>
    hMmax e.v (mem_values.mpr ⟨e, hb, rfl⟩))
  have hcand : M ∈ qcands num den l := List.mem_filter.mpr
    ⟨hMs, by rw [hall]; exact decide_eq_true (Nat.mul_le_mul_right _ hnd)⟩
  unfold quantile
  cases h : (qcands num den l).min? with
  | none => rw [min?_eq_none_iff.mp h] at hcand; exact nomatch hcand
  | some _ => rfl

theorem median_isSome {l : List Entry} (hl : l ≠ []) : (median l).isSome :=
  quantile_isSome hl (by decide)

theorem median_box (ok : Nat → Bool) (xs : List Entry) {m : Int}
    (hbad : mass (bad ok xs) < mass (good ok xs)) (hm : median xs = some m) :
    (∃ e ∈ good ok xs, e.v ≤ m) ∧ (∃ e ∈ good ok xs, m ≤ e.v) := by
  have hsplit := mass_split ok xs
  have hc := quantile_cand hm
  constructor
  ·
    refine Decidable.byContradiction (fun hne => ?_)
    have hgt : ∀ e ∈ good ok xs, m < e.v := fun e hb =>
      Int.not_le.mp (fun hle => hne ⟨e, hb, hle⟩)
    have h0 := massLe_eq_zero_of_all_gt hgt
    have hsp := massLe_split m ok xs
    have hbad_le := massLe_le_mass m (bad ok xs)
    omega
  ·
    refine Decidable.byContradiction (fun hne => ?_)
    have hlt : ∀ e ∈ good ok xs, e.v < m := fun e hb =>
      Int.not_le.mp (fun hle => hne ⟨e, hb, hle⟩)
    have hgood_ne : good ok xs ≠ [] := by
      intro h; rw [h] at hbad; exact Nat.not_lt_zero _ hbad
    obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ hgood_ne
    obtain ⟨M, hMs, hMmax⟩ := exists_max (mem_values.mpr ⟨b0, hb0, rfl⟩)
    have hall : massLe M (good ok xs) = mass (good ok xs) := massLe_eq_mass_of_all_le (fun e hb =>
      hMmax e.v (mem_values.mpr ⟨e, hb, rfl⟩))
    have hsp := massLe_split M ok xs
    have hmM : m ≤ M := quantile_le hm (values_good_sub hMs) (by omega)
    obtain ⟨e, hb, rfl⟩ := mem_values.mp hMs
    have := hlt e hb
    omega

theorem median_le_of_good_mass (ok : Nat → Bool) (xs : List Entry) {m t : Int}
    (hm : median xs = some m) (ht : t ∈ values (good ok xs))
    (hmass : mass xs ≤ 2 * massLe t (good ok xs)) : m ≤ t := by
  have hsp := massLe_split t ok xs
  exact quantile_le hm (values_good_sub ht) (by omega)

theorem lt_median_of_good_mass (ok : Nat → Bool) (xs : List Entry) {m t : Int}
    (hm : median xs = some m)
    (hmass : 2 * (massLe t (good ok xs) + mass (bad ok xs)) < mass xs) : t < m := by
  refine Int.not_le.mp (fun hmt => ?_)
  have hc := quantile_cand hm
  have hmono := massLe_mono hmt xs
  have hsp := massLe_split t ok xs
  have hbad := massLe_le_mass t (bad ok xs)
  omega

theorem median_le_good_quantile (ok : Nat → Bool) (xs : List Entry) {num den : Nat}
    {m q : Int} (hden : 0 < den) (hm : median xs = some m)
    (hq : quantile num den (good ok xs) = some q)
    (hfrac : den * mass xs ≤ 2 * (num * mass (good ok xs))) : m ≤ q := by
  have hqc := quantile_cand hq
  have hqs := quantile_mem hq
  refine median_le_of_good_mass ok xs hm hqs ?_
  have h2 : den * mass xs ≤ den * (2 * massLe q (good ok xs)) := by
    rw [Nat.mul_left_comm]; omega
  exact Nat.le_of_mul_le_mul_left h2 hden

theorem good_quantile_le_median (ok : Nat → Bool) (xs : List Entry) {num den : Nat}
    {m q : Int} (hm : median xs = some m)
    (hq : quantile num den (good ok xs) = some q)
    (hpos : 0 < num * mass (good ok xs))
    (hfrac : 2 * (num * mass (good ok xs)) + 2 * (den * mass (bad ok xs)) ≤ den * mass xs) :
    q ≤ m := by
  refine Int.not_lt.mp (fun hmq => ?_)
  have hshort := lt_of_lt_quantile hq hpos hmq
  have hc := quantile_cand hm
  have hsp := massLe_split m ok xs
  have hbad := massLe_le_mass m (bad ok xs)
  have h1 : den * mass xs ≤ den * (2 * massLe m xs) := Nat.mul_le_mul_left den (by omega)
  have h2 : den * massLe m xs ≤ den * massLe m (good ok xs) + den * mass (bad ok xs) := by
    rw [hsp, Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_left den hbad) _
  rw [Nat.mul_left_comm] at h1
  omega

theorem quantile_mono_raise {num den : Nat} (l₁ l₂ : List Entry) (e : Entry) {v' : Int}
    (hv : e.v ≤ v') {m m' : Int}
    (hm : quantile num den (l₁ ++ e :: l₂) = some m)
    (hm' : quantile num den (l₁ ++ { e with v := v' } :: l₂) = some m') : m ≤ m' := by
  refine Int.not_lt.mp (fun hlt => ?_)
  have hc' := quantile_cand hm'
  rw [mass_raise] at hc'
  have hc : num * mass (l₁ ++ e :: l₂) ≤ den * massLe m' (l₁ ++ e :: l₂) :=
    Nat.le_trans hc' (Nat.mul_le_mul_left den (massLe_raise m' l₁ l₂ e hv))
  by_cases hex : ∃ x ∈ l₁ ++ e :: l₂, x.v ≤ m'
  · obtain ⟨b0, hb0, hb0t⟩ := hex
    let L := (values (l₁ ++ e :: l₂)).filter (fun x => decide (x ≤ m'))
    have hb0L : b0.v ∈ L :=
      List.mem_filter.mpr ⟨mem_values.mpr ⟨b0, hb0, rfl⟩, decide_eq_true hb0t⟩
    obtain ⟨c, hcL, hcmax⟩ := exists_max hb0L
    have ⟨hcs, hct⟩ := List.mem_filter.mp hcL
    have hct : c ≤ m' := of_decide_eq_true hct
    have hgap : massLe m' (l₁ ++ e :: l₂) = massLe c (l₁ ++ e :: l₂) := massLe_eq_of_gap hct
      (fun x hx hxt =>
        hcmax x.v (List.mem_filter.mpr ⟨mem_values.mpr ⟨x, hx, rfl⟩, decide_eq_true hxt⟩))
    have := quantile_le hm hcs (hgap ▸ hc)
    omega
  · obtain ⟨x, hx, hxv⟩ := mem_values.mp (quantile_mem hm')
    rcases List.mem_append.mp hx with h1 | h2
    · exact hex ⟨x, List.mem_append_left _ h1, Int.le_of_eq hxv⟩
    · rcases List.mem_cons.mp h2 with heq | h2
      · subst heq
        exact hex ⟨e, List.mem_append_right _ List.mem_cons_self,
          Int.le_trans hv (Int.le_of_eq hxv)⟩
      · exact hex ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ h2), Int.le_of_eq hxv⟩

theorem median_mono_raise (l₁ l₂ : List Entry) (e : Entry) {v' : Int} (hv : e.v ≤ v')
    {m m' : Int}
    (hm : median (l₁ ++ e :: l₂) = some m) (hm' : median (l₁ ++ { e with v := v' } :: l₂) = some m') :
    m ≤ m' :=
  quantile_mono_raise l₁ l₂ e hv hm hm'

theorem quantile_perm (num den : Nat) {l l' : List Entry} (h : l.Perm l') :
    quantile num den l = quantile num den l' := by
  have hspec : ∀ q, quantile num den l = some q ↔ quantile num den l' = some q := by
    intro q
    simp only [quantile_eq_some_iff, mem_values_perm h, mass_perm h, massLe_perm _ h]
  cases h1 : quantile num den l with
  | some q => exact ((hspec q).mp h1).symm
  | none =>
    cases h2 : quantile num den l' with
    | none => rfl
    | some q => rw [← hspec q, h1] at h2; exact nomatch h2

theorem median_perm {l l' : List Entry} (h : l.Perm l') : median l = median l' := quantile_perm 1 2 h

end WQ
