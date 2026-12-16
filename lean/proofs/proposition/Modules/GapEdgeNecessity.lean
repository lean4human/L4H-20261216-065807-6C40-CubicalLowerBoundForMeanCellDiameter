import GapEdges
import CellPerturbation

namespace Arrangement

open Polynomial Set Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

theorem corner_zero_node {k : Fin d → ℕ} (s : Fin d → Bool) {m : ℕ}
    (h : (residual (rootPoint (gapCorner k s))).eval (m:ℝ) = 0) :
    ∃ i, gapCorner k s i = (m:ℝ) ∧
      ((m:ℝ) = gapLeft k i ∨ (m:ℝ) = gapRight k i) := by
  rw [residual_rootPoint,eval_monicOfRoots,Finset.prod_eq_zero_iff] at h
  obtain ⟨i,_,hi⟩ := h
  have e := (sub_eq_zero.mp hi).symm
  refine ⟨i,e,?_⟩
  cases hs : s i
  · exact Or.inl (e.symm.trans (by simp [gapCorner,hs]))
  · exact Or.inr (e.symm.trans (by simp [gapCorner,hs]))

theorem edge_only_one {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n)
    {s t : Fin d → Bool}
    (edge : edge605 (gapCell k n) (rootPoint (gapCorner k s)) (rootPoint (gapCorner k t))) :
    ∃ i, s i ≠ t i ∧ ∀ j, j ≠ i → s j = t j := by
  let A := signed (sampleForms d n) (gapSign k n)
  let B := bounds (sampleBounds d n) (gapSign k n)
  let x := rootPoint (gapCorner k s)
  let y := rootPoint (gapCorner k t)
  obtain ⟨ne,L,Ly,maximum,segment⟩ := edge
  obtain ⟨i,diff⟩ : ∃ i, s i ≠ t i := by
    by_contra! all
    exact ne (congrArg (fun v => rootPoint (gapCorner k v)) (funext all))
  refine ⟨i,diff,?_⟩
  intro j ji
  by_contra! dj
  let v := Function.update s i (t i)
  let z := rootPoint (gapCorner k v)
  let p := (1/2:ℝ) • x+(1/2:ℝ) • y
  have xm : x ∈ closedCell A B := gap_weak (corner_mem _ _)
  have ym : y ∈ closedCell A B := gap_weak (corner_mem _ _)
  have zm : z ∈ closedCell A B := gap_weak (corner_mem _ _)
  have pm : p ∈ closedCell A B := by
    have h := mix_mem xm ym (t := 1/2) (by norm_num) (by norm_num)
    simpa only [show (1:ℝ)-1/2 = 1/2 by norm_num] using h
  have Lp : L p = L x := by
    have same : L y = L x := Ly
    simp only [p,map_add,map_smul,smul_eq_mul,same]
    ring
  have sameActive (l : Fin n) (h : A l p = B l) : A l z = B l := by
    obtain ⟨a,b⟩ := common_active xm ym h
    obtain ⟨q,qe,qg⟩ := corner_zero_node s ((zero_of_boundary l).mpr a)
    have yt : gapCorner k t q = (l.val:ℝ) :=
      (root_at_node (corner_mem _ _) q qg sep).mp ((zero_of_boundary l).mpr b)
    have vu : gapCorner k v q = (l.val:ℝ) := by
      by_cases qi : q = i
      · subst q
        simpa only [v,gapCorner,Function.update_self] using yt
      · simpa only [v,gapCorner,Function.update_of_ne qi] using qe
    exact (zero_of_boundary l).mp ((root_at_node (corner_mem _ _) q qg sep).mpr vu)
  have Lz : L z = L x :=
    (exposed_contains pm L (fun w hw => (maximum w hw).trans_eq Lp.symm) sameActive).trans Lp
  obtain ⟨u,_,_,zu⟩ := segment z zm Lz
  obtain ⟨l,lc,lg⟩ := endpoint_node room s j
  have ze : A l z = B l := by
    apply (zero_of_boundary l).mp
    apply (root_at_node (corner_mem _ _) j lg sep).mpr
    simpa only [z,v,gapCorner,Function.update_of_ne ji] using lc.symm
  have xe : A l x = B l :=
    (zero_of_boundary l).mp ((root_at_node (corner_mem _ _) j lg sep).mpr lc.symm)
  have yn : A l y ≠ B l := by
    intro ye
    have mt := (root_at_node (corner_mem _ _) j lg sep).mp ((zero_of_boundary l).mpr ye)
    apply dj
    have e := lc.symm.trans mt.symm
    cases hs : s j <;> cases ht : t j <;>
      simp [gapCorner,hs,ht,(gap_lt k j).ne,(gap_lt k j).ne'] at e ⊢
  have eval := congrArg (A l) zu
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ze,xe] at eval
  have product : u * (A l y-B l) = 0 := by linarith only [eval]
  have uz := (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr yn)
  have zx : z = x := by simpa [uz] using zu
  have h := congrFun (cornerPoint_injective sep zx) i
  exact diff (by simpa only [v,Function.update_self] using h.symm)

end Arrangement
