import WQ.Quantile
import WQ.Witness.Weaken

/-!
# Witness.Quantile

Witnesses for `WQ/Quantile.lean`, in the same form as `Witness/Entry.lean`.

`zs` has six observations of total weight 11, of which the two from sources 6 and 4 (weight 3)
are untrusted and high; its weighted lower median is 9. In `outHi` and `outLo` the untrusted
source outweighs the trusted one.
-/

namespace WQ.Witness

open WQ

namespace Fx

def zs : List Entry := [⟨3, 2, -6⟩, ⟨8, 1, 4⟩, ⟨1, 3, 9⟩, ⟨5, 2, 13⟩, ⟨6, 1, 30⟩, ⟨4, 2, 31⟩]

def okZ (k : Nat) : Bool := decide (k ≠ 6 ∧ k ≠ 4)

def outHi : List Entry := [⟨2, 2, -3⟩, ⟨7, 3, 50⟩]

def outLo : List Entry := [⟨2, 2, 40⟩, ⟨7, 3, -8⟩]

def ok2 (k : Nat) : Bool := k == 2

end Fx

open Fx

theorem quantile_cand.wit : 1 * mass zs ≤ 2 * massLe 9 zs :=
  quantile_cand (num := 1) (den := 2) (l := zs) (q := 9) (by decide)

theorem quantile_cand.drop_hq : ¬ weaken% quantile_cand hq := fun h => by
  have := h (num := 1) (den := 2) (l := zs) (q := -20)
  revert this; decide

theorem quantile_mem.wit : (9 : Int) ∈ values zs :=
  quantile_mem (num := 1) (den := 2) (l := zs) (q := 9) (by decide)

theorem quantile_mem.drop_hq : ¬ weaken% quantile_mem hq := fun h => by
  have := h (num := 1) (den := 2) (l := zs) (q := 7)
  revert this; decide

theorem quantile_le.wit : (9 : Int) ≤ 13 :=
  quantile_le (num := 1) (den := 2) (l := zs) (q := 9) (c := 13) (by decide) (by decide)
    (by decide)

theorem quantile_le.drop_hq : ¬ weaken% quantile_le hq := fun h => by
  have := h (num := 1) (den := 2) (l := zs) (q := 100) (c := 13) (by decide) (by decide)
  revert this; decide

theorem quantile_le.drop_hc : ¬ weaken% quantile_le hc := fun h => by
  have := h (num := 0) (den := 2) (l := zs) (q := -6) (c := -100) (by decide) (by decide)
  revert this; decide

theorem quantile_le.drop_hcand : ¬ weaken% quantile_le hcand := fun h => by
  have := h (num := 1) (den := 2) (l := zs) (q := 9) (c := -6) (by decide) (by decide)
  revert this; decide

theorem lt_of_lt_quantile.wit : 2 * massLe 5 zs < 1 * mass zs :=
  lt_of_lt_quantile (num := 1) (den := 2) (l := zs) (q := 9) (t := 5) (by decide) (by decide)
    (by decide)

theorem lt_of_lt_quantile.drop_hq : ¬ weaken% lt_of_lt_quantile hq := fun h => by
  have := h (num := 1) (den := 2) (l := zs) (q := 100) (t := 50) (by decide) (by decide)
  revert this; decide

theorem lt_of_lt_quantile.drop_hpos : ¬ weaken% lt_of_lt_quantile hpos := fun h => by
  have := h (num := 0) (den := 2) (l := zs) (q := -6) (t := -7) (by decide) (by decide)
  revert this; decide

theorem lt_of_lt_quantile.drop_ht : ¬ weaken% lt_of_lt_quantile ht := fun h => by
  have := h (num := 1) (den := 2) (l := zs) (q := 9) (t := 9) (by decide) (by decide)
  revert this; decide

theorem quantile_isSome.wit : (quantile 1 2 zs).isSome = true :=
  quantile_isSome (num := 1) (den := 2) (l := zs) (List.cons_ne_nil _ _) (by decide)

theorem quantile_isSome.drop_hl : ¬ weaken% quantile_isSome hl := fun h => by
  have := h (num := 1) (den := 2) (l := []) (by decide)
  revert this; decide

theorem quantile_isSome.drop_hnd : ¬ weaken% quantile_isSome hnd := fun h => by
  have := h (num := 3) (den := 2) (l := zs) (List.cons_ne_nil _ _)
  revert this; decide

theorem median_isSome.wit : (median zs).isSome = true :=
  median_isSome (l := zs) (List.cons_ne_nil _ _)

theorem median_isSome.drop_hl : ¬ weaken% median_isSome hl := fun h => by
  have := h (l := [])
  revert this; decide

theorem median_box.wit : (∃ e ∈ good okZ zs, e.v ≤ 9) ∧ (∃ e ∈ good okZ zs, 9 ≤ e.v) :=
  median_box okZ zs (m := 9) (by decide) (by decide)

theorem median_box.drop_hbad : ¬ weaken% median_box hbad := fun h => by
  obtain ⟨e, he, hle⟩ := (h ok2 outHi (m := 50) (by decide)).2
  have eq : good ok2 outHi = [⟨2, 2, -3⟩] := by decide
  rw [eq] at he
  cases he with
  | head => revert hle; decide
  | tail _ he => cases he

theorem median_box.drop_hm : ¬ weaken% median_box hm := fun h => by
  have := (h okZ zs (m := 1000) (by decide)).2
  revert this; decide

theorem median_le_of_good_mass.wit : (9 : Int) ≤ 9 :=
  median_le_of_good_mass okZ zs (m := 9) (t := 9) (by decide) (by decide) (by decide)

theorem median_le_of_good_mass.drop_hm : ¬ weaken% median_le_of_good_mass hm := fun h => by
  have := h okZ zs (m := 1000) (t := 9) (by decide) (by decide)
  revert this; decide

theorem median_le_of_good_mass.drop_ht : ¬ weaken% median_le_of_good_mass ht := fun h => by
  have := h (fun _ => true) [⟨4, 0, 8⟩] (m := 8) (t := 3) (by decide) (by decide)
  revert this; decide

theorem median_le_of_good_mass.drop_hmass : ¬ weaken% median_le_of_good_mass hmass := fun h => by
  have := h okZ zs (m := 9) (t := -6) (by decide) (by decide)
  revert this; decide

theorem lt_median_of_good_mass.wit : (-6 : Int) < 9 :=
  lt_median_of_good_mass okZ zs (m := 9) (t := -6) (by decide) (by decide)

theorem lt_median_of_good_mass.drop_hm : ¬ weaken% lt_median_of_good_mass hm := fun h => by
  have := h okZ zs (m := -20) (t := -6) (by decide)
  revert this; decide

theorem lt_median_of_good_mass.drop_hmass : ¬ weaken% lt_median_of_good_mass hmass := fun h => by
  have := h okZ zs (m := 9) (t := 13) (by decide)
  revert this; decide

theorem median_le_good_quantile.wit : (9 : Int) ≤ 9 :=
  median_le_good_quantile okZ zs (num := 3) (den := 4) (by decide) (by decide) (by decide)
    (by decide)

theorem median_le_good_quantile.drop_hden : ¬ weaken% median_le_good_quantile hden := fun h => by
  have := h okZ zs (num := 0) (den := 0) (m := 9) (q := -6) (by decide) (by decide) (by decide)
  revert this; decide

theorem median_le_good_quantile.drop_hm : ¬ weaken% median_le_good_quantile hm := fun h => by
  have := h okZ zs (num := 3) (den := 4) (m := 50) (q := 9) (by decide) (by decide) (by decide)
  revert this; decide

theorem median_le_good_quantile.drop_hq : ¬ weaken% median_le_good_quantile hq := fun h => by
  have := h okZ zs (num := 3) (den := 4) (m := 9) (q := -100) (by decide) (by decide) (by decide)
  revert this; decide

theorem median_le_good_quantile.drop_hfrac : ¬ weaken% median_le_good_quantile hfrac := fun h => by
  have := h ok2 outHi (num := 1) (den := 2) (m := 50) (q := -3) (by decide) (by decide) (by decide)
  revert this; decide

theorem good_quantile_le_median.wit : (-6 : Int) ≤ 9 :=
  good_quantile_le_median okZ zs (num := 1) (den := 4) (by decide) (by decide) (by decide)
    (by decide)

theorem good_quantile_le_median.drop_hm : ¬ weaken% good_quantile_le_median hm := fun h => by
  have := h okZ zs (num := 1) (den := 4) (m := -50) (q := -6) (by decide) (by decide) (by decide)
  revert this; decide

theorem good_quantile_le_median.drop_hq : ¬ weaken% good_quantile_le_median hq := fun h => by
  have := h okZ zs (num := 1) (den := 4) (m := 9) (q := 100) (by decide) (by decide) (by decide)
  revert this; decide

theorem good_quantile_le_median.drop_hpos : ¬ weaken% good_quantile_le_median hpos := fun h => by
  have := h ok2 outLo (num := 0) (den := 0) (m := -8) (q := 40) (by decide) (by decide) (by decide)
  revert this; decide

theorem good_quantile_le_median.drop_hfrac : ¬ weaken% good_quantile_le_median hfrac := fun h => by
  have := h ok2 outLo (num := 1) (den := 2) (m := -8) (q := 40) (by decide) (by decide) (by decide)
  revert this; decide

theorem quantile_mono_raise.wit : (3 : Int) ≤ 12 :=
  quantile_mono_raise (num := 1) (den := 2) [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := 20)
    (by decide) (by decide) (by decide)

theorem quantile_mono_raise.drop_hv : ¬ weaken% quantile_mono_raise hv := fun h => by
  have := h (num := 1) (den := 2) [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := -5) (m := 3) (m' := -1)
    (by decide) (by decide)
  revert this; decide

theorem quantile_mono_raise.drop_hm : ¬ weaken% quantile_mono_raise hm := fun h => by
  have := h (num := 1) (den := 2) [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := 20) (m := 50) (m' := 12)
    (by decide) (by decide)
  revert this; decide

theorem quantile_mono_raise.drop_hm' : ¬ weaken% quantile_mono_raise hm' := fun h => by
  have := h (num := 1) (den := 2) [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := 20) (m := 3) (m' := -9)
    (by decide) (by decide)
  revert this; decide

theorem median_mono_raise.wit : (3 : Int) ≤ 12 :=
  median_mono_raise [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := 20) (by decide) (by decide)
    (by decide)

theorem median_mono_raise.drop_hv : ¬ weaken% median_mono_raise hv := fun h => by
  have := h [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := -5) (m := 3) (m' := -1) (by decide)
    (by decide)
  revert this; decide

theorem median_mono_raise.drop_hm : ¬ weaken% median_mono_raise hm := fun h => by
  have := h [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := 20) (m := 50) (m' := 12) (by decide)
    (by decide)
  revert this; decide

theorem median_mono_raise.drop_hm' : ¬ weaken% median_mono_raise hm' := fun h => by
  have := h [⟨5, 2, -1⟩] [⟨9, 1, 12⟩] ⟨3, 2, 3⟩ (v' := 20) (m := 3) (m' := -9) (by decide)
    (by decide)
  revert this; decide

theorem quantile_perm.wit :
    quantile 1 2 [⟨5, 2, -1⟩, ⟨3, 2, 3⟩] = quantile 1 2 [⟨3, 2, 3⟩, ⟨5, 2, -1⟩] :=
  quantile_perm 1 2 (.swap _ _ [])

theorem quantile_perm.drop_h : ¬ weaken% quantile_perm h := fun h => by
  have := h 1 2 (l := [⟨0, 3, -2⟩]) (l' := [⟨0, 3, 5⟩])
  revert this; decide

theorem median_perm.wit : median [⟨5, 2, -1⟩, ⟨3, 2, 3⟩] = median [⟨3, 2, 3⟩, ⟨5, 2, -1⟩] :=
  median_perm (.swap _ _ [])

theorem median_perm.drop_h : ¬ weaken% median_perm h := fun h => by
  have := h (l := [⟨0, 3, -2⟩]) (l' := [⟨0, 3, 5⟩])
  revert this; decide

end WQ.Witness
