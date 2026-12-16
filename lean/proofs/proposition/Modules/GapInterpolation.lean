import GapCoordinates

namespace Arrangement

open Polynomial Set Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

theorem monic_update (z : Fin d → ℝ) (i : Fin d) (u : ℝ) :
    monicOfRoots (Function.update z i u) =
      (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, (X-C (z j)))*(X-C u) := by
  unfold monicOfRoots
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

theorem residual_mix (x y : E605 d) (t : ℝ) :
    residual ((1-t) • x+t • y) = (1-t) • residual x+t • residual y := by
  simp only [residual, map_add, LinearEquiv.map_smul, Submodule.coe_add, Submodule.coe_smul]
  module

theorem rootPoint_mix (z : Fin d → ℝ) (i : Fin d) (u v t : ℝ) :
    rootPoint (Function.update z i ((1-t)*u+t*v)) =
      (1-t) • rootPoint (Function.update z i u)+t • rootPoint (Function.update z i v) := by
  apply residual_injective
  simp only [residual_mix,residual_rootPoint,monic_update]
  rw [Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul]
  rw [Polynomial.C_add,Polynomial.C_mul,Polynomial.C_mul,show C (1-t) = 1-C t by simp]
  ring

theorem update_mem {k : Fin d → ℕ} {z : Fin d → ℝ} (hz : z ∈ box (gapLeft k) (gapRight k))
    (i : Fin d) {u : ℝ} (hu : u ∈ Icc (gapLeft k i) (gapRight k i)) :
    Function.update z i u ∈ box (gapLeft k) (gapRight k) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using (Set.mem_Icc.mp hu)
  · simpa only [Function.update_of_ne h] using hz j

theorem root_at_node {k : Fin d → ℕ} {z : Fin d → ℝ} (hz : z ∈ box (gapLeft k) (gapRight k))
    (i : Fin d) {j : ℕ} (hj : (j:ℝ) = gapLeft k i ∨ (j:ℝ) = gapRight k i)
    (sep : disjointGaps k) :
    ((residual (rootPoint z)).eval (j:ℝ) = 0) ↔ z i = (j:ℝ) := by
  rw [residual_rootPoint,eval_monicOfRoots,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q,_,hq⟩
    have jz : (j:ℝ) = z q := sub_eq_zero.mp hq
    have lo : gapLeft k i ≤ (j:ℝ) := by
      rcases hj with h | h
      · rw [h]
      · rw [h]
        unfold gapLeft gapRight
        exact_mod_cast Nat.le_succ (k i)
    have hi : (j:ℝ) ≤ gapRight k i := by
      rcases hj with h | h
      · rw [h]
        unfold gapLeft gapRight
        exact_mod_cast Nat.le_succ (k i)
      · rw [h]
    rcases lt_trichotomy q i with h | rfl | h
    · have dis : gapRight k q < gapLeft k i := by
        unfold gapRight gapLeft
        exact_mod_cast sep q i h
      exact False.elim (lo.not_gt (by linarith only [(hz q).2,jz,dis]))
    · exact jz.symm
    · have dis : gapRight k i < gapLeft k q := by
        unfold gapRight gapLeft
        exact_mod_cast sep i q h
      exact False.elim (hi.not_gt (by linarith only [(hz q).1,jz,dis]))
  · intro eq
    exact ⟨i,Finset.mem_univ _,sub_eq_zero.mpr eq.symm⟩

end Arrangement
