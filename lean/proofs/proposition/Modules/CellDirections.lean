import Mathlib
import Target

namespace Arrangement

open Filter Topology Set

variable {d n : ℕ}

def closedCell (a : Forms605 d n) (b : Fin n → ℝ) : Set (E605 d) :=
  {x | ∀ i, a i x ≤ b i}

def strictCell (a : Forms605 d n) (b : Fin n → ℝ) : Set (E605 d) :=
  {x | ∀ i, a i x < b i}

def directions (a : Forms605 d n) := closedCell a (fun _ => 0)

theorem bounded_iff_norm {P : Set (E605 d)} :
    bounded605 P ↔ ∃ r : ℝ, ∀ x ∈ P, ‖x‖ ≤ r := by
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨max r 0,fun x hx => (pi_norm_le_iff_of_nonneg (le_max_right r 0)).mpr
      (fun j => (Real.norm_eq_abs _).symm ▸ (hr x hx j).trans (le_max_left r 0))⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,fun x hx j => (Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm x j).trans (hr x hx)⟩

theorem ray_in_cell {a : Forms605 d n} {b : Fin n → ℝ}
    {x v : E605 d} (hx : x ∈ closedCell a b) (hv : v ∈ directions a)
    {t : ℝ} (ht : 0 ≤ t) : x+t • v ∈ closedCell a b := by
  intro i
  rw [map_add,map_smul,smul_eq_mul]
  exact (add_le_add le_rfl (mul_nonpos_of_nonneg_of_nonpos ht (hv i))).trans (by simpa using hx i)

theorem bounded_no_ray {a : Forms605 d n} {b : Fin n → ℝ}
    (nonempty : (closedCell a b).Nonempty)
    (bounded : bounded605 (closedCell a b)) : ∀ v ∈ directions a, v = 0 := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨r,bd⟩ := bounded_iff_norm.mp bounded
  intro v hv
  by_contra ne
  have vp := norm_pos_iff.mpr ne
  let t := (r+‖x‖+1)/‖v‖
  have t0 : 0 ≤ t := div_nonneg (by linarith only [bd x hx,norm_nonneg x]) vp.le
  have h := bd _ (ray_in_cell hx hv t0)
  have htri := norm_sub_le (x+t • v) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t0] at htri
  have mul : t*‖v‖ = r+‖x‖+1 := div_mul_cancel₀ _ vp.ne'
  linarith only [h,htri,mul]

theorem not_bounded_ray {a : Forms605 d n} {b : Fin n → ℝ}
    (hb : ¬ bounded605 (closedCell a b)) : ∃ v ∈ directions a, ‖v‖ = 1 := by
  have hx : ∀ j : ℕ, ∃ x ∈ closedCell a b, (j:ℝ)+1 < ‖x‖ := by
    intro j
    by_contra! h
    exact hb (bounded_iff_norm.mpr ⟨j+1,h⟩)
  choose x hx hd using hx
  let y (j : ℕ) : E605 d := ‖x j‖⁻¹ • x j
  have norm_y (j) : ‖y j‖ = 1 := by
    have hp : 0 < ‖x j‖ := (by positivity : 0 < (j:ℝ)+1).trans (hd j)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  obtain ⟨v,_,φ,hφ,lim⟩ := (isCompact_closedBall (0 : E605 d) 1).tendsto_subseq
    (x := y) (fun j => by simp [Metric.mem_closedBall,dist_zero_right,norm_y j])
  have nv : ‖v‖ = 1 := by
    apply tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp lim)
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).congr'
    exact Eventually.of_forall (fun j => (norm_y (φ j)).symm)
  refine ⟨v,fun i => ?_,nv⟩
  have div0 : Tendsto (fun j : ℕ => ‖x j‖⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (show (j:ℝ) ≤ (j:ℝ)+1 by linarith).trans (hd j).le
  have iz : Tendsto (fun j => ‖x (φ j)‖⁻¹ * b i) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul] using (div0.comp hφ.tendsto_atTop).mul_const (b i)
  have ilim : Tendsto (fun j => a i (y (φ j))) atTop (𝓝 (a i v)) :=
    (LinearMap.continuous_of_finiteDimensional (a i)).continuousAt.tendsto.comp lim
  apply le_of_tendsto_of_tendsto' ilim iz
  intro j
  unfold y
  rw [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx (φ j) i) (by positivity)

theorem bounded_iff_directions {a : Forms605 d n} {b : Fin n → ℝ}
    (h : (closedCell a b).Nonempty) :
    bounded605 (closedCell a b) ↔ ∀ v ∈ directions a, v = 0 := by
  refine ⟨bounded_no_ray h,?_⟩
  intro hz
  by_contra hb
  obtain ⟨v,hv,hn⟩ := not_bounded_ray hb
  rw [hz v hv,norm_zero] at hn
  exact zero_ne_one hn

end Arrangement
