import GapSigns

namespace Arrangement

open Polynomial Set Filter Topology Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

theorem gap_flip {k : Fin d → ℕ} (sep : disjointGaps k) (i : Fin d) :
    (monicOfRoots (midGap k)).eval (gapLeft k i) *
    (monicOfRoots (midGap k)).eval (gapRight k i) < 0 := by
  rw [eval_monicOfRoots,eval_monicOfRoots,← Finset.prod_mul_distrib]
  have close (j : Fin d) :
      gapLeft k j < midGap k j ∧ midGap k j < gapRight k j := by
    simp only [gapLeft,gapRight,midGap,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  have at_i : (gapLeft k i-midGap k i)*(gapRight k i-midGap k i) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr (close i).1) (sub_pos.mpr (close i).2)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine mul_neg_of_pos_of_neg (Finset.prod_pos (fun j hj => ?_)) at_i
  have ne : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne ne with ji | ij
  · have h : gapRight k j < gapLeft k i := by unfold gapRight gapLeft; exact_mod_cast sep j i ji
    refine mul_pos (sub_pos.mpr ((close j).2.trans h)) (sub_pos.mpr ?_)
    exact (close j).2.trans (h.trans ((close i).1.trans (close i).2))
  · have h : gapRight k i < gapLeft k j := by unfold gapRight gapLeft; exact_mod_cast sep i j ij
    refine mul_pos_of_neg_of_neg (sub_neg.mpr ?_) (sub_neg.mpr (h.trans (close j).1))
    exact (close i).1.trans ((close i).2.trans (h.trans (close j).1))

theorem weak_root_choice (p : ℝ[X]) (l r : Fin d → ℝ)
    (hr : ∀ i, l i < r i)
    (flip : ∀ i, p.eval (l i)*p.eval (r i) ≤ 0) :
    ∃ z ∈ box l r, ∀ i, p.eval (z i) = 0 := by
  have each (i : Fin d) : ∃ x ∈ Icc (l i) (r i), p.eval x = 0 := by
    by_cases h : p.eval (l i)*p.eval (r i) = 0
    · rcases mul_eq_zero.mp h with hl | hu
      · exact ⟨l i,⟨le_rfl,(hr i).le⟩,hl⟩
      · exact ⟨r i,⟨(hr i).le,le_rfl⟩,hu⟩
    · have signs := mul_neg_iff.mp ((flip i).lt_of_ne h)
      have continuity := p.continuous.continuousOn (s := Icc (l i) (r i))
      rcases signs with h | h
      · exact intermediate_value_Icc' (hr i).le continuity ⟨h.2.le,h.1.le⟩
      · exact intermediate_value_Icc (hr i).le continuity ⟨h.1.le,h.2.le⟩
  choose z hz hpoly using each
  exact ⟨z,fun i => hz i,hpoly⟩

theorem weak_sample_sign {k : Fin d → ℕ} {x : E605 d} {i : Fin n}
    (hx : x ∈ closedCell (signed (sampleForms d n) (gapSign k n)) (bounds (sampleBounds d n) (gapSign k n))) :
    if (monicOfRoots (midGap k)).eval (i.val:ℝ) > 0 then 0 ≤ (residual x).eval (i.val:ℝ)
    else (residual x).eval (i.val:ℝ) ≤ 0 := by
  have h := hx i
  rw [residual_eval]
  by_cases z : 0 < (monicOfRoots (midGap k)).eval (i.val:ℝ)
  · change (signed (sampleForms d n) (gapSign k n)) i x ≤ _ at h
    simp [signed,bounds,gapSign,z] at h ⊢
    exact h
  · change (signed (sampleForms d n) (gapSign k n)) i x ≤ _ at h
    simp [signed,bounds,gapSign,z] at h ⊢
    exact h

theorem cell_roots {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n) {x : E605 d}
    (hx : x ∈ closedCell (signed (sampleForms d n) (gapSign k n)) (bounds (sampleBounds d n) (gapSign k n))) :
    ∃ z ∈ box (gapLeft k) (gapRight k), residual x = monicOfRoots z := by
  have flip (i : Fin d) : (residual x).eval (gapLeft k i)*(residual x).eval (gapRight k i) ≤ 0 := by
    let a : Fin n := ⟨k i,by have h := room i; omega⟩
    let b : Fin n := ⟨k i+1,room i⟩
    have aa := weak_sample_sign (i := a) hx
    have bb := weak_sample_sign (i := b) hx
    have sign := mul_neg_iff.mp (gap_flip sep i)
    rcases sign with h | h
    · rw [ite_eq_left (show 0 < (monicOfRoots (midGap k)).eval (a.val:ℝ) from h.1)] at aa
      rw [ite_eq_right (show ¬ 0 < (monicOfRoots (midGap k)).eval (b.val:ℝ) from not_lt_of_ge h.2.le)] at bb
      exact mul_nonpos_of_nonneg_of_nonpos aa bb
    · rw [ite_eq_right (show ¬ 0 < (monicOfRoots (midGap k)).eval (a.val:ℝ) from not_lt_of_ge h.1.le)] at aa
      rw [ite_eq_left (show 0 < (monicOfRoots (midGap k)).eval (b.val:ℝ) from h.2)] at bb
      exact mul_nonpos_of_nonpos_of_nonneg aa bb
  obtain ⟨z,hz,r⟩ := weak_root_choice (residual x) (gapLeft k) (gapRight k)
    (fun i => by unfold gapLeft gapRight; exact_mod_cast Nat.lt_succ_self (k i)) flip
  exact ⟨z,hz,monic_determined (residual_degree x) (residual_monic x) (separated_box sep hz) r⟩

end Arrangement
