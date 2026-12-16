import SignedCells

namespace Arrangement

open Set Filter Topology Finset
open scoped Classical

variable {d n : ℕ}

theorem near_closed {a : Forms605 d n} {b : Fin n → ℝ} {x v : E605 d}
    (hx : x ∈ closedCell a b)
    (hv : ∀ j, a j x = b j → a j v = 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e → x+t • v ∈ closedCell a b := by
  let I := (Finset.univ : Finset (Fin n)).filter (fun j => a j x < b j)
  let U := ⋂ j ∈ I, {t : ℝ | a j (x+t • v) < b j}
  have op : IsOpen U := by
    apply isOpen_biInter_finset
    intro j _
    exact isOpen_lt ((a j).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
  have zero : (0:ℝ) ∈ U := by
    simp only [U,Set.mem_iInter,Set.mem_ofPred_eq,zero_smul,add_zero]
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  obtain ⟨e,hp,sub⟩ := Metric.isOpen_iff.mp op 0 zero
  refine ⟨e,hp,fun t ht j => ?_⟩
  have close : t ∈ U := sub (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  by_cases stric : a j x < b j
  · have jm : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,stric⟩
    exact ((Set.mem_iInter.mp (Set.mem_iInter.mp close j) jm) : a j (x+t • v) < b j).le
  · have eq := le_antisymm (hx j) (le_of_not_gt stric)
    rw [map_add,map_smul,hv j eq,smul_zero,add_zero,eq]

theorem common_active {a : Forms605 d n} {b : Fin n → ℝ} {x y : E605 d}
    (hx : x ∈ closedCell a b) (hy : y ∈ closedCell a b) {j : Fin n}
    (h : a j ((1/2:ℝ) • x+(1/2:ℝ) • y) = b j) :
    a j x = b j ∧ a j y = b j := by
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact ⟨by linarith only [hx j,hy j,h],by linarith only [hx j,hy j,h]⟩

theorem exposed_contains {a : Forms605 d n} {b : Fin n → ℝ} {p z : E605 d}
    (hp : p ∈ closedCell a b) (L : E605 d →ₗ[ℝ] ℝ)
    (maximal : ∀ w ∈ closedCell a b, L w ≤ L p)
    (same : ∀ j, a j p = b j → a j z = b j) :
    L z = L p := by
  obtain ⟨e,ep,near⟩ := near_closed (v := z-p) hp (fun j eq => by
    rw [map_sub,same j eq,eq,sub_self])
  have pos : 0 < e/2 := by linarith
  have tiny : |e/2| < e := by rw [abs_of_pos pos]; linarith
  have plus := maximal _ (near (e/2) tiny)
  have minus := maximal _ (near (-(e/2)) (by rwa [abs_neg]))
  simp only [map_add,map_smul,map_sub,smul_eq_mul,add_le_iff_nonpos_right] at plus minus
  have h1 := nonpos_of_mul_nonpos_right plus pos
  have h2 := nonneg_of_mul_nonpos_right minus (by linarith only [pos])
  linarith only [h1,h2]

end Arrangement
