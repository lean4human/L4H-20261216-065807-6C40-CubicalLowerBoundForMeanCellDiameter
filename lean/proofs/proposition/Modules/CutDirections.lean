import CutStrict

namespace Arrangement

open Set Finset

variable {d n : ℕ}

def withHead (g : E605 d →ₗ[ℝ] ℝ) (a : Forms605 d n) : Forms605 d (n+1) :=
  Fin.cons g a

def headBounds (c : ℝ) (b : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons c b

theorem mem_closed_head {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    {x : E605 d} :
    x ∈ closedCell (withHead g a) (headBounds c b) ↔ x ∈ closedCell a b ∧ g x ≤ c := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [withHead,headBounds] using h i.succ,by simpa [withHead,headBounds] using h 0⟩
  · rintro ⟨h,hg⟩ i
    induction i using Fin.cases with
    | zero => exact hg
    | succ i => exact h i

theorem mem_strict_head {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    {x : E605 d} :
    x ∈ strictCell (withHead g a) (headBounds c b) ↔ x ∈ strictCell a b ∧ g x < c := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [withHead,headBounds] using h i.succ,by simpa [withHead,headBounds] using h 0⟩
  · rintro ⟨h,hg⟩ i
    induction i using Fin.cases with
    | zero => exact hg
    | succ i => exact h i

theorem mem_directions_head {a : Forms605 d n} {g : E605 d →ₗ[ℝ] ℝ} {x : E605 d} :
    x ∈ directions (withHead g a) ↔ x ∈ directions a ∧ g x ≤ 0 := by
  have eq : (fun _ : Fin (n+1) => (0:ℝ)) = headBounds 0 (fun _ => 0) := by
    funext i
    induction i using Fin.cases <;> rfl
  unfold directions
  rw [eq,mem_closed_head]

theorem point_cone_split {a : Forms605 d n} {g : E605 d →ₗ[ℝ] ℝ}
    (no_line : ∀ x ∈ directions a, ∀ y ∈ directions a, ∀ u v : ℝ,
      0 < u → 0 < v → u • x+v • y = 0 → x = 0)
    (section_bounded : ∀ x ∈ directions a, g x = 0 → x = 0)
    (left_unbounded : ∃ x ∈ directions a, x ≠ 0 ∧ g x ≤ 0)
    (right_unbounded : ∃ x ∈ directions a, x ≠ 0 ∧ 0 ≤ g x) : False := by
  obtain ⟨x,hx,x0,xg⟩ := left_unbounded
  obtain ⟨y,hy,y0,yg⟩ := right_unbounded
  have xl : g x < 0 := xg.lt_of_ne (fun e => x0 (section_bounded x hx e))
  have yl : 0 < g y := yg.lt_of_ne (fun e => y0 (section_bounded y hy e.symm))
  let z := (g y) • x+(-g x) • y
  have zd : z ∈ directions a := directions_add hx hy yl.le (neg_pos.mpr xl).le
  have zg : g z = 0 := by
    unfold z
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  exact x0 (no_line x hx y hy _ _ yl (neg_pos.mpr xl) (section_bounded z zd zg))

theorem one_side_bounded {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    (no_line : ∀ x ∈ directions a, ∀ y ∈ directions a, ∀ u v : ℝ,
      0 < u → 0 < v → u • x+v • y = 0 → x = 0)
    (section_bounded : ∀ x ∈ directions a, g x = 0 → x = 0)
    :
    bounded605 (closedCell (withHead g a) (headBounds c b)) ∨
      bounded605 (closedCell (withHead (-g) a) (headBounds (-c) b)) := by
  by_contra! hx
  obtain ⟨x,hxl,x1⟩ := not_bounded_ray hx.1
  obtain ⟨y,hyr,y1⟩ := not_bounded_ray hx.2
  obtain ⟨hx,xg⟩ := mem_directions_head.mp hxl
  obtain ⟨hy,yg⟩ := mem_directions_head.mp hyr
  have x0 : x ≠ 0 := fun e => by simp [e] at x1
  have y0 : y ≠ 0 := fun e => by simp [e] at y1
  exact point_cone_split no_line section_bounded ⟨x,hx,x0,xg⟩
    ⟨y,hy,y0,by simpa using yg⟩

end Arrangement
