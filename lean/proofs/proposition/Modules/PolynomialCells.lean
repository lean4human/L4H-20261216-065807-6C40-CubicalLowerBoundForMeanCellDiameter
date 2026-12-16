import SampleArrangement

namespace Arrangement

open Polynomial Finset
open scoped Polynomial Classical BigOperators

noncomputable def monicOfRoots {d : ℕ} (z : Fin d → ℝ) : ℝ[X] :=
  ∏ i, (X - C (z i))

theorem degree_monicOfRoots {d : ℕ} (z : Fin d → ℝ) :
    (monicOfRoots z).degree = d := by
  unfold monicOfRoots
  rw [Polynomial.degree_prod]
  simp [Polynomial.degree_X_sub_C]

theorem leading_monicOfRoots {d : ℕ} (z : Fin d → ℝ) : (monicOfRoots z).Monic := by
  unfold monicOfRoots
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))

theorem eval_monicOfRoots {d : ℕ} (z : Fin d → ℝ) (t : ℝ) :
    (monicOfRoots z).eval t = ∏ i, (t-z i) := by
  unfold monicOfRoots
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem coords_exists {d : ℕ} (z : Fin d → ℝ) :
    ∃ x : E605 d, (X:ℝ[X])^d - (toPoly d x).1 = monicOfRoots z := by
  let p : ℝ[X] := X^d - monicOfRoots z
  have hX : ((X:ℝ[X])^d).Monic := monic_X.pow d
  have hP : (monicOfRoots z).Monic := leading_monicOfRoots z
  have ne : (monicOfRoots z).degree = ((X:ℝ[X])^d).degree := by
    rw [degree_monicOfRoots,Polynomial.degree_X_pow]
  have pdeg : p.degree < (d : WithBot ℕ) := by
    have lt := Polynomial.degree_sub_lt_left ne.symm hX.ne_zero (hX.trans hP.symm)
    simpa [p,Polynomial.degree_X_pow] using lt
  let q : Polynomial.degreeLT ℝ d := ⟨p,Polynomial.mem_degreeLT.mpr pdeg⟩
  refine ⟨(toPoly d).symm q,?_⟩
  rw [LinearEquiv.apply_symm_apply]
  change (X:ℝ[X])^d-((X:ℝ[X])^d-monicOfRoots z) = _
  abel

end Arrangement
