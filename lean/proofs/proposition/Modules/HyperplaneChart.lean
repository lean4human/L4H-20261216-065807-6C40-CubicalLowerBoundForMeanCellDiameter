import CutCount

namespace Arrangement

open Set Finset
open scoped Classical

variable {d n : ℕ}

noncomputable def kerChart (g : E605 (d+1) →ₗ[ℝ] ℝ) (hn : g ≠ 0) :
    E605 d ≃ₗ[ℝ] g.ker :=
  LinearEquiv.ofFinrankEq (R := ℝ) (E605 d) (↥g.ker) (by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    simp [E605] at h ⊢
    omega)

noncomputable def kerMap (g : E605 (d+1) →ₗ[ℝ] ℝ) (hn : g ≠ 0) : E605 d →ₗ[ℝ] E605 (d+1) :=
  g.ker.subtype.comp (kerChart g hn).toLinearMap

theorem kerMap_zero (g : E605 (d+1) →ₗ[ℝ] ℝ) (hn : g ≠ 0) (z : E605 d) :
    g (kerMap g hn z) = 0 :=
  LinearMap.mem_ker.mp (kerChart g hn z).2

theorem kerMap_inj (g : E605 (d+1) →ₗ[ℝ] ℝ) (hn : g ≠ 0) :
    Function.Injective (kerMap g hn) :=
  fun _ _ h => (kerChart g hn).injective (Subtype.ext h)

theorem kerMap_onto (g : E605 (d+1) →ₗ[ℝ] ℝ) (hn : g ≠ 0)
    {y : E605 (d+1)} (hz : g y = 0) : ∃ z, kerMap g hn z = y := by
  obtain ⟨z,hz⟩ := (kerChart g hn).surjective ⟨y,LinearMap.mem_ker.mpr hz⟩
  exact ⟨z,congrArg Subtype.val hz⟩

theorem anchor_exists (g : E605 (d+1) →ₗ[ℝ] ℝ) (hn : g ≠ 0) (c : ℝ) :
    ∃ x, g x = c := by
  have he : ∃ y, g y ≠ 0 := by
    by_contra! h
    apply hn
    exact LinearMap.ext (fun x => h x)
  obtain ⟨y,hy⟩ := he
  refine ⟨(c/g y) • y,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy]

noncomputable def inducedForms (a : Forms605 (d+1) n)
    (g : E605 (d+1) →ₗ[ℝ] ℝ) (gn : g ≠ 0) : Forms605 d n :=
  fun i => (a i).comp (kerMap g gn)

def inducedBounds (a : Forms605 (d+1) n) (b : Fin n → ℝ) (x : E605 (d+1)) :
    Fin n → ℝ := fun i => b i - a i x

theorem anchor_chart_surj {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0)
    {x y : E605 (d+1)} (eq : g y = g x) :
    ∃ z, x + kerMap g gn z = y := by
  have hy : g (y-x) = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨z,hz⟩ := kerMap_onto g gn hy
  exact ⟨z,by rw [hz,add_sub_cancel]⟩

theorem induced_closed {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) (x : E605 (d+1)) (z : E605 d) :
    z ∈ closedCell (inducedForms a g gn) (inducedBounds a b x) ↔
      x+kerMap g gn z ∈ closedCell a b := by
  apply forall_congr'
  intro i
  change a i (kerMap g gn z) ≤ b i-a i x ↔ a i (x+kerMap g gn z) ≤ b i
  rw [map_add]
  constructor <;> intro h <;> linarith only [h]

theorem induced_strict {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) (x : E605 (d+1)) (z : E605 d) :
    z ∈ strictCell (inducedForms a g gn) (inducedBounds a b x) ↔
      x+kerMap g gn z ∈ strictCell a b := by
  apply forall_congr'
  intro i
  change a i (kerMap g gn z) < b i-a i x ↔ a i (x+kerMap g gn z) < b i
  rw [map_add]
  constructor <;> intro h <;> linarith only [h]

theorem cross_iff_induced {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {x : E605 (d+1)} {c : ℝ} (hx : g x = c) :
    (∃ y ∈ strictCell a b, g y = c) ↔
      (strictCell (inducedForms a g gn) (inducedBounds a b x)).Nonempty := by
  constructor
  · rintro ⟨y,hy,hc⟩
    obtain ⟨z,rfl⟩ := anchor_chart_surj gn (hc.trans hx.symm)
    exact ⟨z,(induced_strict gn x z).mpr hy⟩
  · rintro ⟨z,hz⟩
    exact ⟨x+kerMap g gn z,(induced_strict gn x z).mp hz,by rw [map_add,kerMap_zero,hx,add_zero]⟩

theorem sliced_bound_iff_induced {a : Forms605 (d+1) n} {b : Fin n → ℝ}
    {g : E605 (d+1) →ₗ[ℝ] ℝ} (gn : g ≠ 0) {x : E605 (d+1)} {c : ℝ} (hx : g x = c)
    (cross : ∃ y ∈ strictCell a b, g y = c) :
    bounded605 (weakSlice a b g c) ↔
      bounded605 (closedCell (inducedForms a g gn) (inducedBounds a b x)) := by
  have nonempty : (closedCell (inducedForms a g gn) (inducedBounds a b x)).Nonempty :=
    ((cross_iff_induced gn hx).mp cross).mono (fun _ h => closed_of_strict h)
  rw [slice_bounded_iff cross,bounded_iff_directions nonempty]
  constructor
  · intro h z hz
    have hz' : kerMap g gn z ∈ directions a := hz
    exact kerMap_inj g gn ((h _ hz' (kerMap_zero g gn z)).trans (map_zero _).symm)
  · intro h y hy yg
    obtain ⟨z,rfl⟩ := kerMap_onto g gn yg
    have hz : z ∈ directions (inducedForms a g gn) := hy
    rw [h z hz,map_zero]

end Arrangement
