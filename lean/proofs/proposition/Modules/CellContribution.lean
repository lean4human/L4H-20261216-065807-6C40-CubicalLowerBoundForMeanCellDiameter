import CellSigns

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

variable {d n : ℕ}

theorem cell_contribution {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    (hs : simple605 a b) (dn : d ≤ n) (gn : g ≠ 0) (s : Fin n → Bool) :
    (if Fin.cons true s ∈ cells605 (withHead g a) (headBounds c b) then 1 else 0 : ℕ) +
    (if Fin.cons false s ∈ cells605 (withHead g a) (headBounds c b) then 1 else 0) =
    (if s ∈ cells605 a b then 1 else 0) + (if s ∈ sliceCells a b g c then 1 else 0) := by
  let a' := signed a s
  let b' := bounds b s
  have head (z : Bool) := count_head_mem a b g c s z
  have left : Fin.cons true s ∈ cells605 (withHead g a) (headBounds c b) ↔
      (∃ x ∈ strictCell a' b', g x < c) ∧
      bounded605 (closedCell (withHead g a') (headBounds c b')) := by
    simpa [a',b'] using head true
  have right : Fin.cons false s ∈ cells605 (withHead g a) (headBounds c b) ↔
      (∃ x ∈ strictCell a' b', c < g x) ∧
      bounded605 (closedCell (withHead (-g) a') (headBounds (-c) b')) := by
    simpa [a',b'] using head false
  simp only [left,right,cells_mem,slice_mem]
  change _ = (if (strictCell a' b').Nonempty ∧ bounded605 (closedCell a' b') then 1 else 0) + _
  by_cases cross : ∃ x ∈ strictCell a' b', g x = c
  · have sides := strict_cut a' b' g c gn cross
    have feasible : (strictCell a' b').Nonempty := by
      obtain ⟨x,hx,_⟩ := cross
      exact ⟨x,hx⟩
    simp only [show signed a s = a' from rfl,show bounds b s = b' from rfl,
      sides.1,sides.2,feasible,cross,true_and]
    exact split_count (fun x hx y hy u v hu hv he => signed_pointed hs dn s hx hy hu hv he) cross
  · have nc : ¬ ((∃ x ∈ strictCell a' b', g x < c) ∧ (∃ x ∈ strictCell a' b', c < g x)) :=
      fun h => cross (cut_from_sides a' b' g c h.1 h.2)
    have l (side : ∃ x ∈ strictCell a' b', g x < c) :
        closedCell (withHead g a') (headBounds c b') = closedCell a' b' := by
      ext x
      rw [mem_closed_head]
      exact ⟨And.left,fun h => ⟨h,weak_side_of_no_other side (fun r => nc ⟨side,r⟩) x h⟩⟩
    have r (side : ∃ x ∈ strictCell a' b', c < g x) :
        closedCell (withHead (-g) a') (headBounds (-c) b') = closedCell a' b' := by
      have sl : ∃ x ∈ strictCell a' b', (-g) x < -c := by simpa using side
      have nr : ¬ ∃ x ∈ strictCell a' b', -c < (-g) x := by
        intro u
        exact nc ⟨by simpa using u,side⟩
      ext x
      rw [mem_closed_head]
      exact ⟨And.left,fun h => ⟨h,weak_side_of_no_other sl nr x h⟩⟩
    change (if (∃ x ∈ strictCell a' b', g x < c) ∧ _ then 1 else 0) +
      (if (∃ x ∈ strictCell a' b', c < g x) ∧ _ then 1 else 0) =
      (if (strictCell a' b').Nonempty ∧ _ then 1 else 0) +
      (if (∃ x ∈ strictCell a' b', g x = c) ∧ _ then 1 else 0)
    by_cases feasible : (strictCell a' b').Nonempty
    · rcases feasible_has_side feasible gn c with side | side
      · have nr : ¬ ∃ x ∈ strictCell a' b', c < g x := fun w => nc ⟨side,w⟩
        simp [cross,feasible,side,nr,l side]
      · have nl : ¬ ∃ x ∈ strictCell a' b', g x < c := fun w => nc ⟨w,side⟩
        simp [cross,feasible,side,nl,r side]
    · have nl : ¬ ∃ x ∈ strictCell a' b', g x < c := fun ⟨x,hx,_⟩ => feasible ⟨x,hx⟩
      have nr : ¬ ∃ x ∈ strictCell a' b', c < g x := fun ⟨x,hx,_⟩ => feasible ⟨x,hx⟩
      simp [cross,feasible,nl,nr]

end Arrangement
