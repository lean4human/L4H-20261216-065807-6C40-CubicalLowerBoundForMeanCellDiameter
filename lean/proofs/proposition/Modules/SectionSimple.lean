import HyperplaneChart

namespace Arrangement

open Set Finset
open scoped Classical

variable {d n : ℕ}

theorem eval_surjective {a : Forms605 d n} {b : Fin n → ℝ} (hs : simple605 a b)
    {I : Finset (Fin n)} (hi : I.card = d) :
    Function.Surjective (fun x : E605 d => fun i : I => a i.1 x) := by
  let F : E605 d →ₗ[ℝ] (I → ℝ) := LinearMap.pi (fun i : I => a i.1)
  have dim : Module.finrank ℝ (E605 d) = Module.finrank ℝ (I → ℝ) := by
    simp [E605,hi]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) dim).mp
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  obtain ⟨x,hx,unique⟩ := hs.2.1 I hi
  have hv' (i : Fin n) (h : i ∈ I) : a i v = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) ⟨i,h⟩
  have eq := unique (x+v) (fun i h => by rw [map_add,hv' i h,add_zero,hx i h])
  have z := add_left_cancel (eq.trans (add_zero x).symm)
  simpa only [z] using (Submodule.zero_mem (⊥ : Submodule ℝ (E605 d)))

def succEmbed (n : ℕ) : Fin n ↪ Fin (n+1) :=
  ⟨Fin.succ,Fin.succ_injective _⟩

def addZero {n : ℕ} (T : Finset (Fin n)) : Finset (Fin (n+1)) :=
  insert 0 (T.map (succEmbed n))

theorem zero_addZero {T : Finset (Fin n)} : (0 : Fin (n+1)) ∈ addZero T :=
  Finset.mem_insert_self _ _

theorem succ_mem_addZero {T : Finset (Fin n)} {i : Fin n} :
    i.succ ∈ addZero T ↔ i ∈ T := by
  rw [addZero,Finset.mem_insert]
  simp [succEmbed,Fin.succ_ne_zero]

theorem addZero_card (T : Finset (Fin n)) : (addZero T).card = T.card+1 := by
  unfold addZero
  rw [Finset.card_insert_of_notMem,Finset.card_map]
  intro h
  obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero i eq

theorem simple_tail {a : Forms605 d n} {b : Fin n → ℝ} {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ}
    (hs : simple605 (withHead g a) (headBounds c b)) : simple605 a b := by
  refine ⟨fun i => hs.1 i.succ,?_,?_⟩
  · intro T h
    obtain ⟨x,hx,ux⟩ := hs.2.1 (T.map (succEmbed n)) (by simpa using h)
    refine ⟨x,fun i hi => hx i.succ (Finset.mem_map.mpr ⟨i,hi,rfl⟩),?_⟩
    intro y hy
    apply ux y
    rintro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact hy i hi
  · intro T h
    rintro ⟨x,hx⟩
    apply hs.2.2 (T.map (succEmbed n)) (by simpa using h)
    refine ⟨x,?_⟩
    rintro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact hx i hi

theorem section_equalities {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {x : E605 (d+1)} {c : ℝ}
    (hx : g x = c) {T : Finset (Fin n)} (v : E605 d) :
    (∀ i ∈ T, inducedForms a g gn i v = inducedBounds a b x i) ↔
      (∀ i ∈ addZero T, withHead g a i (x+kerMap g gn v) = headBounds c b i) := by
  constructor
  · intro h i hi
    induction i using Fin.cases with
    | zero =>
      change g (x+kerMap g gn v) = c
      rw [map_add,hx,kerMap_zero,add_zero]
    | succ i =>
      have e := h i (succ_mem_addZero.mp hi)
      change a i (kerMap g gn v) = b i-a i x at e
      change a i (x+kerMap g gn v) = b i
      rw [map_add]
      linarith only [e]
  · intro h i hi
    have e := h i.succ (succ_mem_addZero.mpr hi)
    change a i (x+kerMap g gn v) = b i at e
    change a i (kerMap g gn v) = b i-a i x
    rw [map_add] at e
    linarith only [e]

theorem section_unique {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {x : E605 (d+1)} {c : ℝ}
    (hx : g x = c) (hs : simple605 (withHead g a) (headBounds c b))
    (T : Finset (Fin n)) (ht : T.card = d) :
    ∃! z : E605 d, ∀ i ∈ T, inducedForms a g gn i z = inducedBounds a b x i := by
  obtain ⟨y,hy,uy⟩ := hs.2.1 (addZero T) (by rw [addZero_card,ht])
  have e : g y = c := hy 0 zero_addZero
  obtain ⟨z,ez⟩ := anchor_chart_surj gn (e.trans hx.symm)
  refine ⟨z,(section_equalities gn hx z).mpr (ez.symm ▸ hy),fun v hv => ?_⟩
  apply kerMap_inj g gn
  have q := uy (x+kerMap g gn v) ((section_equalities gn hx v).mp hv)
  exact add_left_cancel (q.trans ez.symm)

theorem section_no_concurrence {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {x : E605 (d+1)} {c : ℝ}
    (hx : g x = c) (hs : simple605 (withHead g a) (headBounds c b))
    (T : Finset (Fin n)) (ht : T.card = d+1) :
    ¬ ∃ z : E605 d, ∀ i ∈ T, inducedForms a g gn i z = inducedBounds a b x i := by
  rintro ⟨z,hz⟩
  exact hs.2.2 (addZero T) (by rw [addZero_card,ht])
    ⟨x+kerMap g gn z,(section_equalities gn hx z).mp hz⟩

end Arrangement
