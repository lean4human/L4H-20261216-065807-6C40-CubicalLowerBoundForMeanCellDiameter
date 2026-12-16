import SignedCells

namespace Arrangement

open Filter Topology Set Finset

variable {d n : ℕ}

theorem along_strict {a : Forms605 d n} {b : Fin n → ℝ} {x v : E605 d}
    (hx : x ∈ strictCell a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → x+t • v ∈ strictCell a b := by
  have c : Continuous (fun t : ℝ => x+t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have h : (fun t : ℝ => x+t • v) 0 ∈ strictCell a b := by simpa using hx
  have o := (open_strict a b).preimage c
  obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp o 0 h
  exact ⟨ε,ep,fun t ht => sub (by simpa [Metric.mem_ball,Real.dist_eq] using ht)⟩

theorem strict_cut (a : Forms605 d n) (b : Fin n → ℝ)
    (g : E605 d →ₗ[ℝ] ℝ) (c : ℝ) (gn : g ≠ 0)
    (cross : ∃ x ∈ strictCell a b, g x = c) :
    (∃ x ∈ strictCell a b, g x < c) ∧ (∃ x ∈ strictCell a b, c < g x) := by
  obtain ⟨x,hx,hc⟩ := cross
  have ne : ∃ v, g v ≠ 0 := by
    by_contra! h
    apply gn
    apply LinearMap.ext
    intro v
    exact h v
  obtain ⟨v,hv⟩ := ne
  let u := (g v)⁻¹ • v
  have gu : g u = 1 := by simp [u,smul_eq_mul,hv]
  obtain ⟨ε,ep,near⟩ := along_strict (v := u) hx
  have tp : 0 < ε/2 := by positivity
  have le : |ε/2| < ε := by rw [abs_of_pos tp]; linarith
  refine ⟨⟨x+(-(ε/2)) • u,near _ (by rwa [abs_neg]),?_⟩,⟨x+(ε/2) • u,near _ le,?_⟩⟩
  · rw [map_add,map_smul,smul_eq_mul,gu,hc]
    linarith
  · rw [map_add,map_smul,smul_eq_mul,gu,hc]
    linarith

theorem cut_from_sides (a : Forms605 d n) (b : Fin n → ℝ)
    (g : E605 d →ₗ[ℝ] ℝ) (c : ℝ)
    (lo : ∃ x ∈ strictCell a b, g x < c) (hi : ∃ y ∈ strictCell a b, c < g y) :
    ∃ z ∈ strictCell a b, g z = c := by
  obtain ⟨x,hx,hlo⟩ := lo
  obtain ⟨y,hy,hhi⟩ := hi
  let t := (c-g x)/(g y-g x)
  have den : 0 < g y-g x := by linarith
  have tp : 0 < t := div_pos (by linarith) den
  have t1 : t ≤ 1 := (div_le_one den).mpr (by linarith)
  refine ⟨(1-t) • x+t • y,retain_strict (closed_of_strict hx) hy tp t1,?_⟩
  have h : t*(g y-g x) = c-g x := div_mul_cancel₀ _ den.ne'
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [h]

theorem weak_side_of_no_other {a : Forms605 d n} {b : Fin n → ℝ}
    {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    (witness : ∃ y ∈ strictCell a b, g y < c)
    (no_other : ¬ ∃ y ∈ strictCell a b, c < g y) :
    ∀ x ∈ closedCell a b, g x ≤ c := by
  obtain ⟨y,hy,hyc⟩ := witness
  intro x hx
  by_contra! xp
  let t := (g x-c)/(2*(g x-g y))
  have hxy : 0 < g x-g y := by linarith
  have tp : 0 < t := div_pos (by linarith) (by positivity)
  have t1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  apply no_other
  refine ⟨(1-t) • x+t • y,retain_strict hx hy tp t1,?_⟩
  have h : t*(2*(g x-g y)) = g x-c := div_mul_cancel₀ _ (by positivity)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [h,xp]

theorem feasible_has_side {a : Forms605 d n} {b : Fin n → ℝ}
    (nonempty : (strictCell a b).Nonempty) {g : E605 d →ₗ[ℝ] ℝ} (gn : g ≠ 0) (c : ℝ) :
    (∃ x ∈ strictCell a b, g x < c) ∨ (∃ x ∈ strictCell a b, c < g x) := by
  obtain ⟨x,hx⟩ := nonempty
  rcases lt_trichotomy (g x) c with hl | eq | hr
  · exact Or.inl ⟨x,hx,hl⟩
  · exact Or.inl (strict_cut a b g c gn ⟨x,hx,eq⟩).1
  · exact Or.inr ⟨x,hx,hr⟩

end Arrangement
