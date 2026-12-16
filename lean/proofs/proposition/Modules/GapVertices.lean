import GapInterpolation

namespace Arrangement

open Polynomial Set Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

noncomputable def gapCell (k : Fin d → ℕ) (n : ℕ) : Set (E605 d) :=
  closedCell (signed (sampleForms d n) (gapSign k n)) (bounds (sampleBounds d n) (gapSign k n))

noncomputable def gapCorner (k : Fin d → ℕ) (s : Fin d → Bool) (i : Fin d) : ℝ :=
  if s i then gapRight k i else gapLeft k i

theorem gap_lt (k : Fin d → ℕ) (i : Fin d) : gapLeft k i < gapRight k i := by
  unfold gapLeft gapRight
  exact_mod_cast Nat.lt_succ_self (k i)

theorem corner_mem (k : Fin d → ℕ) (s : Fin d → Bool) :
    gapCorner k s ∈ box (gapLeft k) (gapRight k) := by
  intro i
  cases h : s i <;> simp [gapCorner,h,(gap_lt k i).le]

theorem corner_injective (k : Fin d → ℕ) :
    Function.Injective (gapCorner k) := by
  intro s t h
  funext i
  have e := congrFun h i
  cases hs : s i <;> cases ht : t i <;>
    simp [gapCorner,hs,ht,(gap_lt k i).ne,(gap_lt k i).ne'] at e ⊢

theorem cornerPoint_injective {k : Fin d → ℕ} (sep : disjointGaps k) :
    Function.Injective (fun s => rootPoint (gapCorner k s)) := by
  intro s t h
  exact corner_injective k (rootPoint_injOn sep (corner_mem _ _) (corner_mem _ _) h)

theorem endpoint_node {k : Fin d → ℕ} (room : gapRoom k n) (s : Fin d → Bool) (i : Fin d) :
    ∃ j : Fin n, (j.val:ℝ) = gapCorner k s i ∧
      ((j.val:ℝ) = gapLeft k i ∨ (j.val:ℝ) = gapRight k i) := by
  cases h : s i
  · exact ⟨⟨k i,(Nat.lt_succ_self _).trans (room i)⟩,by simp [gapCorner,h,gapLeft],Or.inl rfl⟩
  · exact ⟨⟨k i+1,room i⟩,by simp [gapCorner,h,gapRight],Or.inr rfl⟩

theorem zero_of_boundary {k : Fin d → ℕ} {x : E605 d} (j : Fin n) :
    (residual x).eval (j.val:ℝ) = 0 ↔
      (signed (sampleForms d n) (gapSign k n)) j x = bounds (sampleBounds d n) (gapSign k n) j := by
  rw [residual_eval,sub_eq_zero]
  cases h : gapSign k n j <;> simp [signed,bounds,h,eq_comm]

theorem corner_vertex {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n) (s : Fin d → Bool) :
    vertex605 (gapCell k n) (rootPoint (gapCorner k s)) := by
  refine ⟨gap_weak (corner_mem _ _),?_⟩
  intro y hy z hz sum
  obtain ⟨u,hu,rfl⟩ := rootPoint_rep sep room hy
  obtain ⟨v,hv,rfl⟩ := rootPoint_rep sep room hz
  have eq (i : Fin d) : u i = v i := by
    obtain ⟨j,jc,jg⟩ := endpoint_node room s i
    have root : (residual (rootPoint (gapCorner k s))).eval (j.val:ℝ) = 0 :=
      (root_at_node (corner_mem _ _) i jg sep).mpr jc.symm
    let A := (signed (sampleForms d n) (gapSign k n)) j
    let B := bounds (sampleBounds d n) (gapSign k n) j
    have e : A (rootPoint (gapCorner k s)) = B := (zero_of_boundary j).mp root
    have eval := congrArg A sum
    simp only [map_add] at eval
    have u_le : A (rootPoint u) ≤ B := hy j
    have v_le : A (rootPoint v) ≤ B := hz j
    have ue : A (rootPoint u) = B := by linarith only [eval,e,u_le,v_le]
    have ve : A (rootPoint v) = B := by linarith only [eval,e,u_le,v_le]
    exact ((root_at_node hu i jg sep).mp ((zero_of_boundary j).mpr ue)).trans
      ((root_at_node hv i jg sep).mp ((zero_of_boundary j).mpr ve)).symm
  exact congrArg rootPoint (funext eq)

theorem vertex_corner {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n)
    {x : E605 d} (h : vertex605 (gapCell k n) x) : ∃ s, x = rootPoint (gapCorner k s) := by
  obtain ⟨z,hz,rfl⟩ := rootPoint_rep sep room h.1
  have ends (i : Fin d) : z i = gapLeft k i ∨ z i = gapRight k i := by
    by_contra! no
    have low := (hz i).1.lt_of_ne (Ne.symm no.1)
    have high := (hz i).2.lt_of_ne no.2
    let e := min (z i-gapLeft k i) (gapRight k i-z i)
    have ep : 0 < e := lt_min (sub_pos.mpr low) (sub_pos.mpr high)
    let l := z i-e
    let r := z i+e
    have hl : l ∈ Icc (gapLeft k i) (gapRight k i) := by
      refine ⟨?_,?_⟩
      · have := min_le_left (z i-gapLeft k i) (gapRight k i-z i)
        dsimp [l,e]
        linarith
      · dsimp [l]; linarith only [ep,high]
    have hr : r ∈ Icc (gapLeft k i) (gapRight k i) := by
      refine ⟨?_,?_⟩
      · dsimp [r]; linarith only [ep,low]
      · have := min_le_right (z i-gapLeft k i) (gapRight k i-z i)
        dsimp [r,e]
        linarith
    have mix := rootPoint_mix z i l r (1/2)
    rw [show (1-(1/2:ℝ))*l+1/2*r = z i by dsimp [l,r]; ring,Function.update_eq_self] at mix
    have sum : rootPoint z+rootPoint z =
        rootPoint (Function.update z i l)+rootPoint (Function.update z i r) := by
      rw [mix]
      module
    have eq := h.2 _ (gap_weak (update_mem hz i hl)) _ (gap_weak (update_mem hz i hr)) sum
    have uv := congrFun (rootPoint_injOn sep (update_mem hz i hl) (update_mem hz i hr) eq) i
    rw [Function.update_self,Function.update_self] at uv
    dsimp [l,r] at uv
    linarith
  let s (i : Fin d) := decide (z i = gapRight k i)
  refine ⟨s,congrArg rootPoint (funext fun i => ?_)⟩
  rcases ends i with a | b
  · simp [gapCorner,s,a,(gap_lt k i).ne]
  · simp [gapCorner,s,b]

end Arrangement
