import CutDirections

namespace Arrangement

open Set
open scoped Classical

variable {d n : ℕ}

def weakSlice (a : Forms605 d n) (b : Fin n → ℝ) (g : E605 d →ₗ[ℝ] ℝ) (c : ℝ) :=
  {x ∈ closedCell a b | g x = c}

theorem slice_bounded_iff {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    (cross : ∃ x ∈ strictCell a b, g x = c) :
    bounded605 (weakSlice a b g c) ↔ ∀ v ∈ directions a, g v = 0 → v = 0 := by
  have eq : weakSlice a b g c =
      closedCell (withHead g (withHead (-g) a)) (headBounds c (headBounds (-c) b)) := by
    ext x
    rw [mem_closed_head,mem_closed_head]
    change (x ∈ closedCell a b ∧ g x = c) ↔ (x ∈ closedCell a b ∧ (-g) x ≤ -c) ∧ g x ≤ c
    simp only [LinearMap.neg_apply,neg_le_neg_iff]
    constructor
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨hx,le_rfl⟩,le_rfl⟩
    · rintro ⟨⟨hx,h₁⟩,h₂⟩
      exact ⟨hx,le_antisymm h₂ h₁⟩
  rw [eq]
  obtain ⟨x,hx,hgx⟩ := cross
  have inside : (closedCell (withHead g (withHead (-g) a)) (headBounds c (headBounds (-c) b))).Nonempty :=
    ⟨x,eq ▸ (show x ∈ weakSlice a b g c from ⟨closed_of_strict hx,hgx⟩)⟩
  rw [bounded_iff_directions inside]
  constructor
  · intro h v hv eq
    apply h v
    rw [mem_directions_head,mem_directions_head]
    simp [hv,eq]
  · intro h v hv
    obtain ⟨⟨v₀,h₁⟩,h₂⟩ := mem_directions_head.mp (show v ∈ directions (withHead g (withHead (-g) a)) from hv)
      |>.imp_left mem_directions_head.mp
    exact h v v₀ (le_antisymm h₂ (by simpa using h₁))

theorem bounded_mono {P Q : Set (E605 d)} (sub : P ⊆ Q) (bq : bounded605 Q) :
    bounded605 P := by
  obtain ⟨r,h⟩ := bq
  exact ⟨r,fun x hx j => h x (sub hx) j⟩

theorem split_count {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    (no_line : ∀ x ∈ directions a, ∀ y ∈ directions a, ∀ u v : ℝ,
      0 < u → 0 < v → u • x+v • y = 0 → x = 0)
    (cross : ∃ x ∈ strictCell a b, g x = c) :
    (if bounded605 (closedCell (withHead g a) (headBounds c b)) then 1 else 0 : ℕ) +
    (if bounded605 (closedCell (withHead (-g) a) (headBounds (-c) b)) then 1 else 0) =
    (if bounded605 (closedCell a b) then 1 else 0) +
    (if bounded605 (weakSlice a b g c) then 1 else 0) := by
  let L := closedCell (withHead g a) (headBounds c b)
  let R := closedCell (withHead (-g) a) (headBounds (-c) b)
  let P := closedCell a b
  let S := weakSlice a b g c
  have lp : L ⊆ P := fun _ h => (mem_closed_head.mp h).1
  have rp : R ⊆ P := fun _ h => (mem_closed_head.mp h).1
  have sl : S ⊆ L := fun _ h => mem_closed_head.mpr ⟨h.1,h.2.le⟩
  have sr : S ⊆ R := fun _ h => mem_closed_head.mpr ⟨h.1,by simp [h.2]⟩
  change (if bounded605 L then 1 else 0 : ℕ) + (if bounded605 R then 1 else 0) =
    (if bounded605 P then 1 else 0) + (if bounded605 S then 1 else 0)
  by_cases hp : bounded605 P
  · have hl := bounded_mono lp hp
    have hr := bounded_mono rp hp
    exact by simp [hp,hl,hr,bounded_mono sl hl]
  · have both : bounded605 L → bounded605 R → False := by
      rintro ⟨r,hr⟩ ⟨s,hs⟩
      apply hp
      refine ⟨max r s,fun x hx j => ?_⟩
      by_cases sign : g x ≤ c
      · exact (hr x (mem_closed_head.mpr ⟨hx,sign⟩) j).trans (le_max_left _ _)
      · exact (hs x (mem_closed_head.mpr ⟨hx,by simpa using (le_of_not_ge sign)⟩) j).trans (le_max_right _ _)
    by_cases hs : bounded605 S
    · have one := one_side_bounded (b := b) (c := c) (g := g) no_line ((slice_bounded_iff cross).mp hs)
      rcases one with hl | hr
      · change bounded605 L at hl
        have nr : ¬ bounded605 R := both hl
        simp [hp,hs,hl,nr]
      · change bounded605 R at hr
        have nl : ¬ bounded605 L := fun h => both h hr
        simp [hp,hs,nl,hr]
    · have nl : ¬ bounded605 L := fun h => hs (bounded_mono sl h)
      have nr : ¬ bounded605 R := fun h => hs (bounded_mono sr h)
      simp [hp,hs,nl,nr]

end Arrangement
