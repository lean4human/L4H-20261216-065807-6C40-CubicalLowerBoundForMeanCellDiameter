import CellDirections

namespace Arrangement

open Filter Topology Set Finset

variable {d n : ℕ}

def signed (a : Forms605 d n) (s : Fin n → Bool) : Forms605 d n :=
  fun i => if s i then a i else -a i

def bounds (b : Fin n → ℝ) (s : Fin n → Bool) : Fin n → ℝ :=
  fun i => if s i then b i else -b i

theorem region_eq (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) :
    region605 a b s = closedCell (signed a s) (bounds b s) := by
  ext x
  change (∀ i, _) ↔ (∀ i, (signed a s) i x ≤ (bounds b s) i)
  apply forall_congr'
  intro i
  cases hs : s i <;> simp [signed,bounds,hs]

theorem strict_eq (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) :
    (∃ x : E605 d, ∀ i, if s i then a i x < b i else b i < a i x) ↔
      (strictCell (signed a s) (bounds b s)).Nonempty := by
  apply exists_congr
  intro x
  change (∀ i, _) ↔ (∀ i, (signed a s) i x < (bounds b s) i)
  apply forall_congr'
  intro i
  cases hs : s i <;> simp [signed,bounds,hs]

theorem closed_of_strict {a : Forms605 d n} {b : Fin n → ℝ} {x : E605 d}
    (hx : x ∈ strictCell a b) : x ∈ closedCell a b := fun i => (hx i).le

theorem open_strict (a : Forms605 d n) (b : Fin n → ℝ) : IsOpen (strictCell a b) := by
  have eq : strictCell a b = ⋂ i, {x | a i x < b i} := by ext x; simp [strictCell]
  rw [eq]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt (LinearMap.continuous_of_finiteDimensional (a i)) continuous_const)

theorem retain_strict {a : Forms605 d n} {b : Fin n → ℝ} {x y : E605 d}
    (hx : x ∈ closedCell a b) (hy : y ∈ strictCell a b) {t : ℝ}
    (t0 : 0 < t) (t1 : t ≤ 1) :
    (1-t) • x+t • y ∈ strictCell a b := by
  intro i
  have h := mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr t1)
  have l := mul_lt_mul_of_pos_left (hy i) t0
  change a i ((1-t) • x+t • y) < b i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [h,l]

theorem directions_add {a : Forms605 d n} {x y : E605 d}
    (hx : x ∈ directions a) (hy : y ∈ directions a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s • x+t • y ∈ directions a := by
  intro i
  change a i (s • x+t • y) ≤ 0
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (hx i)) (mul_nonpos_of_nonneg_of_nonpos ht (hy i))

theorem simple_kernel {a : Forms605 d n} {b : Fin n → ℝ}
    (hs : simple605 a b) (le : d ≤ n) {v : E605 d} (hv : ∀ i, a i v = 0) : v = 0 := by
  obtain ⟨I,_,hI⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using le)
  obtain ⟨x,hx,unique⟩ := hs.2.1 I hI
  have eq : x+v = x := unique _ (fun i hi => by rw [map_add,hv,add_zero,hx i hi])
  exact add_left_cancel (eq.trans (add_zero x).symm)

theorem signed_pointed {a : Forms605 d n} {b : Fin n → ℝ}
    (hs : simple605 a b) (le : d ≤ n) (s : Fin n → Bool)
    {x y : E605 d} (hx : x ∈ directions (signed a s)) (hy : y ∈ directions (signed a s))
    {u v : ℝ} (up : 0 < u) (vp : 0 < v) (eq : u • x+v • y = 0) :
    x = 0 := by
  refine simple_kernel hs le (fun i => ?_)
  have h := congrArg ((signed a s) i) eq
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_zero] at h
  have xn := mul_nonpos_of_nonneg_of_nonpos up.le (hx i)
  have yn := mul_nonpos_of_nonneg_of_nonpos vp.le (hy i)
  have mul : u * ((signed a s) i x) = 0 := by linarith only [h,xn,yn]
  have z := (mul_eq_zero.mp mul).resolve_left up.ne'
  cases hi : s i <;> simpa [signed,hi] using z

end Arrangement
