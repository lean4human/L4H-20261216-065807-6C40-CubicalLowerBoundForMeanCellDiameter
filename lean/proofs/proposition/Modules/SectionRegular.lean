import SectionSimple

namespace Arrangement

open Set Finset
open scoped Classical

variable {d n : ℕ}

theorem section_nonzero {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {c : ℝ}
    (hs : simple605 (withHead g a) (headBounds c b)) (dp : 0 < d) (dn : d ≤ n)
    (i : Fin n) :
    inducedForms a g gn i ≠ 0 := by
  have room : d-1 ≤ ((Finset.univ : Finset (Fin n)).erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,hS,sc⟩ := Finset.exists_subset_card_eq room
  have fresh : i ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  let T := insert i S
  have tc : T.card = d := by
    rw [Finset.card_insert_of_notMem fresh,sc]
    omega
  let I := addZero T
  have ic : I.card = d+1 := by rw [addZero_card,tc]
  have ij : i.succ ∈ I := succ_mem_addZero.mpr (Finset.mem_insert_self _ _)
  let y (j : I) : ℝ := if j.1 = i.succ then 1 else 0
  obtain ⟨v,hv⟩ := eval_surjective hs ic y
  have g0 : g v = 0 := by
    have h := congrFun hv ⟨0,zero_addZero⟩
    change g v = y ⟨0,zero_addZero⟩ at h
    simpa [y,Ne.symm (Fin.succ_ne_zero i)] using h
  have a1 : a i v = 1 := by
    have h := congrFun hv ⟨i.succ,ij⟩
    change a i v = y ⟨i.succ,ij⟩ at h
    simpa [y] using h
  obtain ⟨z,rfl⟩ := kerMap_onto g gn g0
  intro zero
  have z0 := DFunLike.congr_fun zero z
  change a i (kerMap g gn z) = 0 at z0
  linarith only [a1,z0]

theorem simple_section {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {x : E605 (d+1)} {c : ℝ}
    (hx : g x = c) (hs : simple605 (withHead g a) (headBounds c b))
    (dp : 0 < d) (dn : d ≤ n) :
    simple605 (inducedForms a g gn) (inducedBounds a b x) :=
  ⟨section_nonzero gn hs dp dn,section_unique gn hx hs,section_no_concurrence gn hx hs⟩

theorem signed_induced {a : Forms605 (d+1) n} {b : Fin n → ℝ} {g : E605 (d+1) →ₗ[ℝ] ℝ}
    (gn : g ≠ 0) (x : E605 (d+1)) (s : Fin n → Bool) :
    inducedForms (signed a s) g gn = signed (inducedForms a g gn) s ∧
    inducedBounds (signed a s) (bounds b s) x = bounds (inducedBounds a b x) s := by
  constructor
  · funext i
    apply LinearMap.ext
    intro z
    cases h : s i <;> simp [inducedForms,signed,h]
  · funext i
    cases h : s i
    · simp [inducedBounds,signed,bounds,h,sub_eq_add_neg,add_comm]
    · simp [inducedBounds,signed,bounds,h]

end Arrangement
