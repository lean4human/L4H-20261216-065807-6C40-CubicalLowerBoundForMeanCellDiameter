import GapVertices

namespace Arrangement

open Polynomial Set Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

theorem mix_mem {a : Forms605 d n} {b : Fin n → ℝ} {x y : E605 d}
    (hx : x ∈ closedCell a b) (hy : y ∈ closedCell a b) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1-t) • x+t • y ∈ closedCell a b := by
  intro j
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (hx j) (sub_nonneg.mpr h1)
  have l := mul_le_mul_of_nonneg_left (hy j) h0
  linarith only [h,l]

theorem corner_agree {k : Fin d → ℕ} {s t : Fin d → Bool} {j : Fin d} (h : s j = t j) :
    gapCorner k s j = gapCorner k t j := by simp only [gapCorner,h]

theorem corner_edge {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n)
    {s t : Fin d → Bool} (i : Fin d) (diff : s i ≠ t i)
    (same : ∀ j, j ≠ i → s j = t j) :
    edge605 (gapCell k n) (rootPoint (gapCorner k s)) (rootPoint (gapCorner k t)) := by
  let A := signed (sampleForms d n) (gapSign k n)
  let B := bounds (sampleBounds d n) (gapSign k n)
  let x := rootPoint (gapCorner k s)
  let y := rootPoint (gapCorner k t)
  let node (j : Fin d) := (endpoint_node room s j).choose
  have hnode (j : Fin d) := (endpoint_node room s j).choose_spec
  let I := (Finset.univ : Finset (Fin d)).erase i
  let L : E605 d →ₗ[ℝ] ℝ := ∑ j ∈ I, A (node j)
  have Lval (z : E605 d) : L z = ∑ j ∈ I, A (node j) z := by
    simp only [L,LinearMap.sum_apply]
  have xeq (j : Fin d) : A (node j) x = B (node j) :=
    (zero_of_boundary _).mp ((root_at_node (corner_mem _ _) j (hnode j).2 sep).mpr (hnode j).1.symm)
  have yeq (j : Fin d) (hj : j ∈ I) : A (node j) y = B (node j) := by
    have eq := corner_agree (k := k) (same j (Finset.ne_of_mem_erase hj))
    exact (zero_of_boundary _).mp
      ((root_at_node (corner_mem _ _) j (hnode j).2 sep).mpr (eq.symm.trans (hnode j).1.symm))
  refine ⟨fun eq => diff (congrFun (cornerPoint_injective sep eq) i),⟨L,?_,?_,?_⟩⟩
  · simp only [Lval]
    exact Finset.sum_congr rfl (fun j hj => (yeq j hj).trans (xeq j).symm)
  · intro z hz
    simp only [Lval]
    exact Finset.sum_le_sum (fun j _ => (hz (node j)).trans_eq (xeq j).symm)
  · intro z hz hL
    obtain ⟨u,hu,he⟩ := rootPoint_rep sep room hz
    have equal (j : Fin d) (hj : j ≠ i) : u j = gapCorner k s j := by
      have kq (l : Fin d) (_ : l ∈ I) : A (node l) z ≤ A (node l) x :=
        (hz (node l)).trans_eq (xeq l).symm
      have jm : j ∈ I := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
      have e : A (node j) z = A (node j) x := by
        by_contra eq
        have lt := Finset.sum_lt_sum kq ⟨j,jm,(kq j jm).lt_of_ne eq⟩
        exact lt.ne (by simpa only [Lval] using hL)
      have r : (residual (rootPoint u)).eval ((node j).val:ℝ) = 0 := by
        rw [he]
        exact (zero_of_boundary _).mpr (e.trans (xeq j))
      exact ((root_at_node hu j (hnode j).2 sep).mp r).trans (hnode j).1
    obtain ⟨v,v0,v1,mix⟩ : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
        (1-v)*gapCorner k s i + v*gapCorner k t i = u i := by
      have h : gapRight k i-gapLeft k i = 1 := by
        simp [gapLeft,gapRight,Nat.cast_add]
      have low := (hu i).1
      have high := (hu i).2
      cases hs : s i <;> cases ht : t i
      · exact (diff (hs.trans ht.symm)).elim
      · refine ⟨u i-gapLeft k i,by linarith only [low],by linarith only [high,h],?_⟩
        simp [gapCorner,hs,ht]
        nlinarith only [h, congrArg (fun z : ℝ => z*(u i-gapLeft k i)) h]
      · refine ⟨gapRight k i-u i,by linarith only [high],by linarith only [low,h],?_⟩
        simp [gapCorner,hs,ht]
        nlinarith only [h, congrArg (fun z : ℝ => z*(gapRight k i-u i)) h]
      · exact (diff (hs.trans ht.symm)).elim
    have ue : Function.update (gapCorner k s) i (u i) = u := by
      funext j
      by_cases h : j = i
      · subst j; rw [Function.update_self]
      · rw [Function.update_of_ne h, equal j h]
    have te : Function.update (gapCorner k s) i (gapCorner k t i) = gapCorner k t := by
      funext j
      by_cases h : j = i
      · subst j; rw [Function.update_self]
      · rw [Function.update_of_ne h,corner_agree (same j h)]
    exact ⟨v,v0,v1,by
      rw [← he,← ue,← mix,rootPoint_mix,Function.update_eq_self,te]⟩

end Arrangement
