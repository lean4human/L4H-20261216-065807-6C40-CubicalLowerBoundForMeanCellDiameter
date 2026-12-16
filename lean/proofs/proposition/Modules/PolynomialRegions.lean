import PolynomialCells

namespace Arrangement

open Polynomial Set Filter Topology Finset
open scoped Polynomial Classical BigOperators

noncomputable def residual {d : ℕ} (x : E605 d) : ℝ[X] :=
  X^d - (toPoly d x).1

theorem residual_degree {d : ℕ} (x : E605 d) :
    (residual x).degree = (d : WithBot ℕ) := by
  have h : ((toPoly d x).1 : ℝ[X]).degree < (d : WithBot ℕ) :=
    Polynomial.mem_degreeLT.mp (toPoly d x).2
  have hd : ((toPoly d x).1 : ℝ[X]).degree < ((X:ℝ[X])^d).degree := by
    rwa [Polynomial.degree_X_pow]
  rw [residual,Polynomial.degree_sub_eq_left_of_degree_lt hd,Polynomial.degree_X_pow]

theorem residual_monic {d : ℕ} (x : E605 d) : (residual x).Monic := by
  have h : ((toPoly d x).1 : ℝ[X]).degree < (d : WithBot ℕ) :=
    Polynomial.mem_degreeLT.mp (toPoly d x).2
  have pd : ((toPoly d x).1 : ℝ[X]).degree < ((X : ℝ[X])^d).degree := by rwa [Polynomial.degree_X_pow]
  change (X^d - (toPoly d x).1).leadingCoeff = 1
  rw [Polynomial.leadingCoeff_sub_of_degree_lt pd]
  exact monic_X.pow d

theorem residual_eval {d n : ℕ} (x : E605 d) (i : Fin n) :
    (residual x).eval (i.val:ℝ) = sampleBounds d n i - sampleForms d n i x := by
  rw [residual,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sample_apply]
  rfl

def box {d : ℕ} (l r : Fin d → ℝ) := {z : Fin d → ℝ | ∀ i, l i ≤ z i ∧ z i ≤ r i}

def openBox {d : ℕ} (l r : Fin d → ℝ) := {z : Fin d → ℝ | ∀ i, l i < z i ∧ z i < r i}

theorem root_choice {d : ℕ} (p : ℝ[X]) (l r : Fin d → ℝ)
    (hr : ∀ i, l i < r i)
    (flip : ∀ i, p.eval (l i)*p.eval (r i) < 0) :
    ∃ z ∈ openBox l r, ∀ i, p.eval (z i) = 0 := by
  have each (i : Fin d) : ∃ x ∈ Ioo (l i) (r i), p.eval x = 0 := by
    have continuity := p.continuous.continuousOn (s := Icc (l i) (r i))
    have hl : p.eval (l i) ≠ 0 := fun h => by simpa [h] using flip i
    have hu : p.eval (r i) ≠ 0 := fun h => by simpa [h] using flip i
    have signs : (p.eval (l i) < 0 ∧ 0 < p.eval (r i)) ∨
        (0 < p.eval (l i) ∧ p.eval (r i) < 0) := by
      have h := mul_neg_iff.mp (flip i)
      tauto
    obtain ⟨x,hx,he⟩ : ∃ x ∈ Icc (l i) (r i), p.eval x = 0 := by
      rcases signs with h | h
      · exact intermediate_value_Icc (hr i).le continuity ⟨h.1.le,h.2.le⟩
      · exact intermediate_value_Icc' (hr i).le continuity ⟨h.2.le,h.1.le⟩
    have a : l i < x := hx.1.lt_of_ne (fun e => hl (e ▸ he))
    have b : x < r i := hx.2.lt_of_ne (fun e => hu (e ▸ he))
    exact ⟨x,⟨a,b⟩,he⟩
  choose z hz hpoly using each
  exact ⟨z,fun i => hz i,hpoly⟩

theorem monic_determined {d : ℕ} {p : ℝ[X]} (pd : p.degree = (d : WithBot ℕ)) (pm : p.Monic)
    {z : Fin d → ℝ} (zi : Function.Injective z) (roots : ∀ i, p.eval (z i) = 0) :
    p = monicOfRoots z := by
  let U := Finset.univ.image z
  have card : U.card = d := by simp [U,Finset.card_image_of_injective _ zi]
  have daux : (p-monicOfRoots z).degree < (d:WithBot ℕ) := by
    rw [← pd]
    exact Polynomial.degree_sub_lt_left (pd.trans (degree_monicOfRoots z).symm)
      pm.ne_zero (pm.trans (leading_monicOfRoots z).symm)
  have diff0 : p-monicOfRoots z = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero U
    · rwa [card]
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      rw [Polynomial.eval_sub,roots,eval_monicOfRoots,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),sub_zero]
  exact sub_eq_zero.mp diff0

end Arrangement
