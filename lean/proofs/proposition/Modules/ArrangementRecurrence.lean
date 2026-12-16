import CellContribution

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

variable {d n : ℕ}

theorem count_add_head {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    (hs : simple605 a b) (dn : d ≤ n) (gn : g ≠ 0) :
    (cells605 (withHead g a) (headBounds c b)).card =
      (cells605 a b).card+(sliceCells a b g c).card := by
  let F := cells605 (withHead g a) (headBounds c b)
  have count : F.card = ∑ s : Fin n → Bool,
      ((if Fin.cons true s ∈ F then 1 else 0 : ℕ) +
      (if Fin.cons false s ∈ F then 1 else 0)) := by
    have h : (∑ t : Fin (n+1) → Bool, if t ∈ F then 1 else 0 : ℕ) =
        ∑ p : Bool × (Fin n → Bool), if Fin.cons p.1 p.2 ∈ F then 1 else 0 := by
      symm
      exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type,Finset.sum_comm] at h
    rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at h
    refine h.trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [Fintype.sum_bool]
  calc
    _ = _ := count
    _ = ∑ s : Fin n → Bool, ((if s ∈ cells605 a b then 1 else 0 : ℕ) +
        (if s ∈ sliceCells a b g c then 1 else 0)) :=
      Finset.sum_congr rfl (fun s _ => cell_contribution hs dn gn s)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1 <;> rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]


end Arrangement
