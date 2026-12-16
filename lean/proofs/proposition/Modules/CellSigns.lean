import SectionRegular

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

variable {d n : ℕ}

def feasible (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) : Prop :=
  (strictCell (signed a s) (bounds b s)).Nonempty

theorem cells_mem {a : Forms605 d n} {b : Fin n → ℝ} {s : Fin n → Bool} :
    s ∈ cells605 a b ↔ feasible a b s ∧ bounded605 (closedCell (signed a s) (bounds b s)) := by
  simp [cells605,feasible,strict_eq,region_eq]

noncomputable def sliceCells (a : Forms605 d n) (b : Fin n → ℝ)
    (g : E605 d →ₗ[ℝ] ℝ) (c : ℝ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun s =>
    (∃ x ∈ strictCell (signed a s) (bounds b s), g x = c) ∧
    bounded605 (weakSlice (signed a s) (bounds b s) g c)

theorem slice_mem {a : Forms605 d n} {b : Fin n → ℝ}
    {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ} {s : Fin n → Bool} :
    s ∈ sliceCells a b g c ↔
    (∃ x ∈ strictCell (signed a s) (bounds b s), g x = c) ∧
    bounded605 (weakSlice (signed a s) (bounds b s) g c) := by simp [sliceCells]

theorem count_head_mem (a : Forms605 d n) (b : Fin n → ℝ)
    (g : E605 d →ₗ[ℝ] ℝ) (c : ℝ) (s : Fin n → Bool) (z : Bool) :
    Fin.cons z s ∈ cells605 (withHead g a) (headBounds c b) ↔
      let h := if z then g else -g
      let k := if z then c else -c
      (∃ x ∈ strictCell (signed a s) (bounds b s), h x < k) ∧
      bounded605 (closedCell (withHead h (signed a s)) (headBounds k (bounds b s))) := by
  rw [cells_mem,feasible]
  have e₁ : signed (withHead g a) (Fin.cons z s) =
      withHead (if z then g else -g) (signed a s) := by
    funext i
    induction i using Fin.cases <;> rfl
  have e₂ : bounds (headBounds c b) (Fin.cons z s) =
      headBounds (if z then c else -c) (bounds b s) := by
    funext i
    induction i using Fin.cases <;> rfl
  rw [e₁,e₂]
  simp only [Set.Nonempty, mem_strict_head]

theorem slice_eq_section {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {p : E605 (d+1)} {c : ℝ} (hp : g p = c) :
    sliceCells a b g c = cells605 (inducedForms a g gn) (inducedBounds a b p) := by
  ext s
  rw [slice_mem,cells_mem,feasible]
  obtain ⟨h₁,h₂⟩ := signed_induced (a := a) (b := b) gn p s
  rw [← h₁,← h₂]
  constructor
  · rintro ⟨cross,bd⟩
    exact ⟨(cross_iff_induced gn hp).mp cross,(sliced_bound_iff_induced gn hp cross).mp bd⟩
  · rintro ⟨inside,bd⟩
    have cross := (cross_iff_induced gn hp).mpr inside
    exact ⟨cross,(sliced_bound_iff_induced gn hp cross).mpr bd⟩

end Arrangement
