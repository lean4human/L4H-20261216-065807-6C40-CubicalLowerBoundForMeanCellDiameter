import ArrangementCount

namespace Arrangement

open Polynomial Finset
open scoped Polynomial Classical

noncomputable def toPoly (d : ℕ) : E605 d ≃ₗ[ℝ] ↥(Polynomial.degreeLT ℝ d) :=
  (Polynomial.degreeLTEquiv ℝ d).symm

noncomputable def sampleForms (d n : ℕ) : Forms605 d n :=
  fun i => (Polynomial.leval (i.val:ℝ)).comp ((Polynomial.degreeLT ℝ d).subtype.comp (toPoly d).toLinearMap)

def sampleBounds (d n : ℕ) : Fin n → ℝ := fun i => (i.val:ℝ)^d

theorem sample_apply {d n : ℕ} (i : Fin n) (x : E605 d) :
    sampleForms d n i x = ((toPoly d x).1 : ℝ[X]).eval (i.val:ℝ) := rfl

theorem node_inj (n : ℕ) : Function.Injective (fun i : Fin n => (i.val:ℝ)) := by
  intro i j h
  change ((i.val:ℕ):ℝ) = (j.val:ℝ) at h
  exact Fin.ext (by exact_mod_cast h)

theorem sample_simple {d n : ℕ} (dp : 0 < d) : simple605 (sampleForms d n) (sampleBounds d n) := by
  refine ⟨?_,?_,?_⟩
  · intro i zero
    let p : ↥(Polynomial.degreeLT ℝ d) := ⟨1,Polynomial.mem_degreeLT.mpr (by simpa using dp)⟩
    have h := LinearMap.congr_fun zero ((toPoly d).symm p)
    change sampleForms d n i ((toPoly d).symm p) = 0 at h
    rw [sample_apply,LinearEquiv.apply_symm_apply] at h
    norm_num [p] at h
  · intro T ht
    let r (i : Fin n) := sampleBounds d n i
    let y (i : Fin n) := (i.val:ℝ)
    have inj : Set.InjOn y ↑T := (node_inj n).injOn
    let p := Lagrange.interpolate T y r
    have pd : p.degree < d := by
      rw [← ht]
      exact Lagrange.degree_interpolate_lt r inj
    let p' : ↥(Polynomial.degreeLT ℝ d) := ⟨p,Polynomial.mem_degreeLT.mpr pd⟩
    let x := (toPoly d).symm p'
    refine ⟨x,?_,?_⟩
    · intro i hi
      rw [sample_apply,show toPoly d x = p' from (toPoly d).apply_symm_apply p']
      exact Lagrange.eval_interpolate_at_node r inj hi
    · intro z hz
      apply (toPoly d).injective
      rw [show toPoly d x = p' from (toPoly d).apply_symm_apply p']
      apply Subtype.ext
      let S := T.image y
      have sc : S.card = d := (Finset.card_image_of_injective T (node_inj n)).trans ht
      apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq S
      · rw [sc]
        exact Polynomial.mem_degreeLT.mp (toPoly d z).2
      · rwa [sc]
      · intro v hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        exact (hz i hi).trans (Lagrange.eval_interpolate_at_node r inj hi).symm
  · intro T ht
    rintro ⟨x,hx⟩
    let y (i : Fin n) := (i.val:ℝ)
    let S := T.image y
    have sc : S.card = d+1 := (Finset.card_image_of_injective T (node_inj n)).trans ht
    let p : ℝ[X] := (toPoly d x).1
    have pd : p.degree < d := Polynomial.mem_degreeLT.mp (toPoly d x).2
    have px : p.degree < ((Polynomial.X : ℝ[X])^d).degree := by
      rw [Polynomial.degree_X_pow]
      exact pd
    have deg : (p-(Polynomial.X : ℝ[X])^d).degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_right_of_degree_lt px,Polynomial.degree_X_pow]
    have zero : p-Polynomial.X^d = 0 := by
      apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero S
      · rw [deg,sc]
        exact_mod_cast (Nat.lt_succ_self d)
      · intro z hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        have h := hx i hi
        rw [sample_apply] at h
        rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X]
        exact sub_eq_zero.mpr h
    rw [zero,Polynomial.degree_zero] at deg
    simp at deg

end Arrangement
