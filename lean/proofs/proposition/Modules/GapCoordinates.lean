import GapRoots

namespace Arrangement

open Polynomial Set Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

noncomputable def rootPoint (z : Fin d → ℝ) : E605 d := (coords_exists z).choose

theorem residual_rootPoint (z : Fin d → ℝ) : residual (rootPoint z) = monicOfRoots z :=
  (coords_exists z).choose_spec

theorem residual_injective : Function.Injective (@residual d) := by
  intro x y eq
  apply (toPoly d).injective
  apply Subtype.ext
  exact sub_right_inj.mp eq

theorem midpoint_mem (k : Fin d → ℕ) : midGap k ∈ openBox (gapLeft k) (gapRight k) := by
  intro i
  simp only [gapLeft,gapRight,midGap,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem gap_weak {k : Fin d → ℕ} {z : Fin d → ℝ} (hz : z ∈ box (gapLeft k) (gapRight k)) :
    rootPoint z ∈ closedCell (signed (sampleForms d n) (gapSign k n))
      (bounds (sampleBounds d n) (gapSign k n)) := by
  intro j
  let factor (i : Fin d) := ((j.val:ℝ)-z i) / ((j.val:ℝ)-midGap k i)
  have sign (i : Fin d) : 0 ≤ factor i ∧ (j.val:ℝ)-midGap k i ≠ 0 := by
    have h := node_factor_sign (midpoint_mem k) j.val i
    by_cases low : j.val ≤ k i
    · have q : (j.val:ℝ)-midGap k i < 0 := by simpa only [ite_eq_left low] using h
      have le : (j.val:ℝ) ≤ gapLeft k i := by unfold gapLeft; exact_mod_cast low
      refine ⟨?_,q.ne⟩
      dsimp [factor]
      rw [show (0:ℝ) ≤ ((j.val:ℝ)-z i)/((j.val:ℝ)-midGap k i) ↔
        (j.val:ℝ)-z i ≤ 0 from by rw [le_div_iff_of_neg q,zero_mul]]
      exact sub_nonpos.mpr (le.trans (hz i).1)
    · have q : 0 < (j.val:ℝ)-midGap k i := by simpa only [ite_eq_right low] using h
      have le : gapRight k i ≤ (j.val:ℝ) := by
        unfold gapRight
        exact_mod_cast (show k i+1 ≤ j.val by omega)
      exact ⟨div_nonneg (sub_nonneg.mpr ((hz i).2.trans le)) q.le,q.ne'⟩
  have eval : (monicOfRoots z).eval (j.val:ℝ) =
      (∏ i, factor i) * (monicOfRoots (midGap k)).eval (j.val:ℝ) := by
    rw [eval_monicOfRoots,eval_monicOfRoots,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (div_mul_cancel₀ _ (sign i).2).symm)
  have r := congrArg (Polynomial.eval (j.val:ℝ)) (residual_rootPoint z)
  rw [residual_eval,eval] at r
  have nonneg : 0 ≤ ∏ i, factor i := Finset.prod_nonneg (fun i _ => (sign i).1)
  change (signed (sampleForms d n) (gapSign k n)) j (rootPoint z) ≤
    bounds (sampleBounds d n) (gapSign k n) j
  by_cases h : 0 < (monicOfRoots (midGap k)).eval (j.val:ℝ)
  · have q := mul_nonneg nonneg h.le
    simp [signed,bounds,gapSign,h]
    linarith only [q,r]
  · have q := mul_nonpos_of_nonneg_of_nonpos nonneg (le_of_not_gt h)
    simp [signed,bounds,gapSign,h]
    linarith only [q,r]

theorem rootPoint_rep {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n) {x : E605 d}
    (hx : x ∈ closedCell (signed (sampleForms d n) (gapSign k n))
      (bounds (sampleBounds d n) (gapSign k n))) :
    ∃ z ∈ box (gapLeft k) (gapRight k), rootPoint z = x := by
  obtain ⟨z,hz,r⟩ := cell_roots sep room hx
  exact ⟨z,hz,residual_injective ((residual_rootPoint z).trans r.symm)⟩

theorem rootPoint_injOn {k : Fin d → ℕ} (sep : disjointGaps k) :
    Set.InjOn rootPoint (box (gapLeft k) (gapRight k)) := by
  intro x hx y hy eq
  have poly : monicOfRoots x = monicOfRoots y := by
    rw [← residual_rootPoint,eq,residual_rootPoint]
  funext i
  have zero : (monicOfRoots y).eval (x i) = 0 := by
    rw [← poly,eval_monicOfRoots]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [eval_monicOfRoots,Finset.prod_eq_zero_iff] at zero
  obtain ⟨j,_,hj⟩ := zero
  have e := sub_eq_zero.mp hj
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have s : gapRight k i < gapLeft k j := by
        unfold gapRight gapLeft
        exact_mod_cast sep i j h
      exact False.elim (((hx i).2.trans_lt (s.trans_le (hy j).1)).ne e)
    · exact h
    · have s : gapRight k j < gapLeft k i := by
        unfold gapRight gapLeft
        exact_mod_cast sep j i h
      exact False.elim (((hy j).2.trans_lt (s.trans_le (hx i).1)).ne e.symm)
  simpa only [same] using e

theorem continuous_root_coeff (I : Finset (Fin d)) (m : ℕ) :
    Continuous (fun z : Fin d → ℝ => (∏ i ∈ I, (X - C (z i))).coeff m) := by
  induction I using Finset.induction_on generalizing m with
  | empty => simpa using (continuous_const : Continuous (fun _ : Fin d → ℝ => (1:ℝ[X]).coeff m))
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi,Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro a _
    apply Continuous.mul _ (ih a.2)
    by_cases zero : a.1 = 0
    · simp only [Polynomial.coeff_sub,Polynomial.coeff_C,ite_eq_left zero]
      exact Continuous.sub (f := fun _ : Fin d → ℝ => (X:ℝ[X]).coeff a.1)
        (g := fun z => z i) continuous_const (continuous_apply i)
    · simpa only [Polynomial.coeff_sub,Polynomial.coeff_C,ite_eq_right zero] using
        (continuous_const :
          Continuous (fun _ : Fin d → ℝ => (X:ℝ[X]).coeff a.1-0))

theorem rootPoint_coord (z : Fin d → ℝ) (i : Fin d) :
    rootPoint z i = ((X:ℝ[X])^d).coeff i - (monicOfRoots z).coeff i := by
  have h : (toPoly d (rootPoint z)).1 = (X:ℝ[X])^d - monicOfRoots z := by
    have r := residual_rootPoint z
    change (X:ℝ[X])^d - (toPoly d (rootPoint z)).1 = monicOfRoots z at r
    simpa [sub_sub_cancel] using (congrArg (fun p : ℝ[X] => (X:ℝ[X])^d-p) r)
  have coeff : ((toPoly d (rootPoint z)).1 : ℝ[X]).coeff i = rootPoint z i :=
    congrFun ((Polynomial.degreeLTEquiv ℝ d).apply_symm_apply (rootPoint z)) i
  rw [← coeff,h,Polynomial.coeff_sub]

theorem gap_bounded {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n) :
    bounded605 (closedCell (signed (sampleForms d n) (gapSign k n))
      (bounds (sampleBounds d n) (gapSign k n))) := by
  let size (z : Fin d → ℝ) := ∑ i, |rootPoint z i|
  have continuous_size : Continuous size := by
    apply continuous_finsetSum
    intro i _
    simp only [rootPoint_coord]
    exact (continuous_const.sub (continuous_root_coeff Finset.univ i.val)).abs
  have compact : IsCompact (box (gapLeft k) (gapRight k)) :=
    isCompact_pi_infinite (fun i => isCompact_Icc (a := gapLeft k i) (b := gapRight k i))
  obtain ⟨m,hm⟩ := compact.bddAbove_image continuous_size.continuousOn
  refine ⟨m,?_⟩
  intro x hx i
  obtain ⟨z,hz,rfl⟩ := rootPoint_rep sep room hx
  have hsum : |rootPoint z i| ≤ size z :=
    Finset.single_le_sum (fun j _ => abs_nonneg (rootPoint z j)) (Finset.mem_univ i)
  exact hsum.trans (hm ⟨z,hz,rfl⟩)

end Arrangement
