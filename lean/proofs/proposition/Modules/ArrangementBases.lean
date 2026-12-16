import ArrangementRecurrence

namespace Arrangement

open Set Finset
open scoped Classical

theorem square_arrangement_empty {d : ℕ} (dp : 0 < d) {a : Forms605 d d} {b : Fin d → ℝ}
    (hs : simple605 a b) : (cells605 a b).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hm
  obtain ⟨feasible,bd⟩ := cells_mem.mp hm
  let I : Finset (Fin d) := Finset.univ
  have hI : I.card = d := by simp [I]
  let w (i : I) : ℝ := if s i.1 then -1 else 1
  obtain ⟨v,hv⟩ := eval_surjective hs hI w
  have applied (i : Fin d) : a i v = if s i then -1 else 1 :=
    congrFun hv ⟨i,Finset.mem_univ i⟩
  have direction : v ∈ directions (signed a s) := by
    intro i
    have p := applied i
    cases hi : s i <;> norm_num [signed,hi] at p ⊢ <;> linarith
  have nonempty : (closedCell (signed a s) (bounds b s)).Nonempty :=
    feasible.mono (fun _ h => closed_of_strict h)
  have zero := bounded_no_ray nonempty bd v direction
  let j : Fin d := ⟨0,dp⟩
  have p := applied j
  rw [zero,map_zero] at p
  cases hi : s j <;> norm_num [hi] at p

theorem zero_cells {n : ℕ} (a : Forms605 0 n) (b : Fin n → ℝ) (ne : ∀ i, b i ≠ 0) :
    (cells605 a b).card = 1 := by
  let s : Fin n → Bool := fun i => decide (0 < b i)
  have z (x : E605 0) : x = 0 := by
    funext i
    exact Fin.elim0 i
  apply Finset.card_eq_one.mpr
  refine ⟨s,?_⟩
  ext t
  rw [Finset.mem_singleton,cells_mem]
  constructor
  · rintro ⟨⟨x,hx⟩,_⟩
    rw [z x] at hx
    funext i
    have h := hx i
    change (signed a t) i 0 < bounds b t i at h
    rw [map_zero] at h
    cases ht : t i
    · have hh : b i < 0 := by simpa [bounds,ht] using h
      simp [s,not_lt_of_ge hh.le]
    · have hh : 0 < b i := by simpa [bounds,ht] using h
      simp [s,hh]
  · rintro rfl
    refine ⟨⟨0,fun i => ?_⟩,⟨0,fun x h j => Fin.elim0 j⟩⟩
    rw [map_zero]
    by_cases pos : 0 < b i
    · simp [bounds,s,pos]
    · have neg : b i < 0 := (le_of_not_gt pos).lt_of_ne (ne i)
      simpa [bounds,s,pos] using neg

theorem section_one_count {n : ℕ} {a : Forms605 1 n} {b : Fin n → ℝ}
    {g : E605 1 →ₗ[ℝ] ℝ} {c : ℝ}
    (hs : simple605 (withHead g a) (headBounds c b)) :
    (sliceCells a b g c).card = 1 := by
  have gn : g ≠ 0 := hs.1 0
  obtain ⟨p,hp⟩ := anchor_exists (d := 0) g gn c
  rw [slice_eq_section gn hp]
  apply zero_cells
  intro i eq
  apply section_no_concurrence gn hp hs ({i} : Finset (Fin n)) (by simp)
  refine ⟨0,?_⟩
  intro j hj
  have ji := Finset.mem_singleton.mp hj
  subst j
  rw [map_zero,eq]

end Arrangement
