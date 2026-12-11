import WQ.Entry
import WQ.Witness.Weaken
import WQ.MinMax

/-!
# Witness.Entry

Witnesses for `WQ/Entry.lean` and `WQ/MinMax.lean`: `X.wit` shows that `X`'s hypotheses can hold
together on a concrete instance; `X.drop_h` shows that `X` is false without hypothesis `h`.
-/

namespace WQ.Witness

open WQ

namespace Fx

/-- Three observations with different weights; one value is negative. -/
def ys : List Entry := [⟨7, 3, -4⟩, ⟨2, 1, 6⟩, ⟨9, 2, 15⟩]

end Fx

open Fx

theorem massLe_mono.wit : massLe (-4) ys ≤ massLe 6 ys :=
  massLe_mono (t := -4) (t' := 6) (by decide) ys

theorem massLe_mono.drop_h : ¬ weaken% massLe_mono h := fun h => by
  have := h (t := 6) (t' := -4) ys
  revert this; decide

theorem massLe_eq_mass_of_all_le.wit : massLe 15 ys = mass ys :=
  massLe_eq_mass_of_all_le (t := 15) (l := ys) (by decide)

theorem massLe_eq_mass_of_all_le.drop_h : ¬ weaken% massLe_eq_mass_of_all_le h := fun h => by
  have := h (t := 6) (l := ys)
  revert this; decide

theorem massLe_eq_zero_of_all_gt.wit : massLe (-5) ys = 0 :=
  massLe_eq_zero_of_all_gt (t := -5) (l := ys) (by decide)

theorem massLe_eq_zero_of_all_gt.drop_h : ¬ weaken% massLe_eq_zero_of_all_gt h := fun h => by
  have := h (t := -4) (l := ys)
  revert this; decide

theorem massLe_eq_of_gap.wit : massLe 11 ys = massLe 6 ys :=
  massLe_eq_of_gap (c := 6) (t := 11) (l := ys) (by decide) (by decide)

theorem massLe_eq_of_gap.drop_h : ¬ weaken% massLe_eq_of_gap h := fun h => by
  have := h (c := -4) (t := 11) (l := ys) (by decide)
  revert this; decide

theorem massLe_eq_of_gap.drop_hct : ¬ weaken% massLe_eq_of_gap hct := fun h => by
  have := h (c := 15) (t := 11) (l := ys) (by decide)
  revert this; decide

theorem exists_le_of_massLe_pos.wit : ∃ e ∈ ys, e.v ≤ 0 :=
  exists_le_of_massLe_pos (t := 0) (l := ys) (by decide)

theorem exists_le_of_massLe_pos.drop_h : ¬ weaken% exists_le_of_massLe_pos h := fun h => by
  obtain ⟨_, he, _⟩ := h (t := 0) (l := [])
  cases he

theorem values_good_sub.wit : (6 : Int) ∈ values ys :=
  values_good_sub (ok := fun k => decide (k < 5)) (xs := ys) (c := 6) (by decide)

theorem values_good_sub.drop_h : ¬ weaken% values_good_sub h := fun h => by
  have := h (ok := fun _ => true) (xs := []) (c := 0)
  cases this

theorem mass_perm.wit : mass [⟨7, 3, -4⟩, ⟨2, 1, 6⟩] = mass [⟨2, 1, 6⟩, ⟨7, 3, -4⟩] :=
  mass_perm (.swap _ _ [])

theorem mass_perm.drop_h : ¬ weaken% mass_perm h := fun h => by
  have := h (l := [⟨1, 2, 3⟩]) (l' := [])
  revert this; decide

theorem massLe_perm.wit : massLe 0 [⟨7, 3, -4⟩, ⟨2, 1, 6⟩] = massLe 0 [⟨2, 1, 6⟩, ⟨7, 3, -4⟩] :=
  massLe_perm 0 (.swap _ _ [])

theorem massLe_perm.drop_h : ¬ weaken% massLe_perm h := fun h => by
  have := h 5 (l := [⟨1, 2, 3⟩]) (l' := [])
  revert this; decide

theorem mem_values_perm.wit :
    (6 : Int) ∈ values [⟨7, 3, -4⟩, ⟨2, 1, 6⟩] ↔ (6 : Int) ∈ values [⟨2, 1, 6⟩, ⟨7, 3, -4⟩] :=
  mem_values_perm (.swap _ _ []) (c := 6)

theorem mem_values_perm.drop_h : ¬ weaken% mem_values_perm h := fun h => by
  have := (h (l := [⟨1, 2, 3⟩]) (l' := []) (c := 3)).mp (.head _)
  cases this

theorem massLe_raise.wit :
    massLe 0 ([⟨7, 3, -4⟩] ++ { (⟨2, 1, 6⟩ : Entry) with v := 20 } :: [⟨9, 2, 15⟩]) ≤
      massLe 0 ([⟨7, 3, -4⟩] ++ ⟨2, 1, 6⟩ :: [⟨9, 2, 15⟩]) :=
  massLe_raise 0 [⟨7, 3, -4⟩] [⟨9, 2, 15⟩] ⟨2, 1, 6⟩ (v' := 20) (by decide)

theorem massLe_raise.drop_hv : ¬ weaken% massLe_raise hv := fun h => by
  have := h 0 [⟨7, 3, -4⟩] [⟨9, 2, 15⟩] ⟨2, 1, 6⟩ (v' := -1)
  revert this; decide

theorem min_eq_left_of_le.wit : min (-2 : Int) 9 = -2 :=
  min_eq_left_of_le (a := -2) (b := 9) (by decide)

theorem min_eq_left_of_le.drop_h : ¬ weaken% min_eq_left_of_le h := fun h => by
  have := h (a := 9) (b := -2)
  revert this; decide

theorem min_eq_right_of_not_le.wit : min (8 : Int) (-1) = -1 :=
  min_eq_right_of_not_le (a := 8) (b := -1) (by decide)

theorem min_eq_right_of_not_le.drop_h : ¬ weaken% min_eq_right_of_not_le h := fun h => by
  have := h (a := -1) (b := 8)
  revert this; decide

theorem exists_max.wit :
    ∃ c ∈ ([4, -2, 11, 0] : List Int), ∀ y ∈ ([4, -2, 11, 0] : List Int), y ≤ c :=
  exists_max (L := [4, -2, 11, 0]) (x := 0) (by decide)

theorem exists_max.drop_hx : ¬ weaken% exists_max hx := fun h => by
  obtain ⟨_, hc, _⟩ := h (L := []) (x := 0)
  cases hc

end WQ.Witness
