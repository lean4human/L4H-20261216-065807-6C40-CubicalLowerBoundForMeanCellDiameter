import GapDiameter
import Mathlib.Data.Finset.Sort

namespace Arrangement

open Polynomial Set Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

theorem gapSign_range {k l : Fin d → ℕ} (ls : disjointGaps l)
    (lr : gapRoom l n) (eq : gapSign k n = gapSign l n) :
    Set.range l ⊆ Set.range k := by
  have hx : rootPoint (midGap k) ∈ gapCell k n :=
    closed_of_strict (gap_strict (midpoint_mem k) (residual_rootPoint _))
  rw [gapCell,eq] at hx
  obtain ⟨z,hz,poly⟩ := cell_roots ls lr hx
  rw [residual_rootPoint] at poly
  rintro _ ⟨i,rfl⟩
  have zero : (monicOfRoots (midGap k)).eval (z i) = 0 := by
    rw [poly,eval_monicOfRoots]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [eval_monicOfRoots,Finset.prod_eq_zero_iff] at zero
  obtain ⟨j,_,hj⟩ := zero
  have ej : z i = midGap k j := sub_eq_zero.mp hj
  have low := (hz i).1
  have high := (hz i).2
  rw [ej] at low high
  simp only [gapLeft,gapRight,midGap,Nat.cast_add,Nat.cast_one] at low high
  have le1 : l i ≤ k j := by
    by_contra! no
    have h : ((k j+1:ℕ):ℝ) ≤ (l i:ℝ) := by exact_mod_cast (show k j+1 ≤ l i by omega)
    push_cast at h
    linarith only [low,h]
  have le2 : k j ≤ l i := by
    by_contra! no
    have h : ((l i+1:ℕ):ℝ) ≤ (k j:ℝ) := by exact_mod_cast (show l i+1 ≤ k j by omega)
    push_cast at h
    linarith only [high,h]
  exact ⟨j,le_antisymm le2 le1⟩

theorem gapSign_inj {k l : Fin d → ℕ} (ks : disjointGaps k) (ls : disjointGaps l)
    (kr : gapRoom k n) (lr : gapRoom l n) (eq : gapSign k n = gapSign l n) : k = l := by
  have km : StrictMono k := fun i j h => (Nat.lt_succ_self _).trans (ks i j h)
  have lm : StrictMono l := fun i j h => (Nat.lt_succ_self _).trans (ls i j h)
  exact km.eq_of_range_eq lm
    (Set.Subset.antisymm (gapSign_range ks kr eq.symm) (gapSign_range ls lr eq))

def gapSubsets (d n : ℕ) : Finset (Finset (Fin (n-d))) := (Finset.univ : Finset (Fin (n-d))).powersetCard d

noncomputable def gapsFrom {S : Finset (Fin (n-d))} (hS : S.card = d) (i : Fin d) : ℕ :=
  ((S.orderIsoOfFin hS i).val).val + i.val

theorem gapsFrom_sep {S : Finset (Fin (n-d))} (hS : S.card = d) : disjointGaps (gapsFrom hS) := by
  intro i j ij
  have h := (S.orderIsoOfFin hS).strictMono ij
  change ((S.orderIsoOfFin hS i).val).val < ((S.orderIsoOfFin hS j).val).val at h
  have hi : i.val < j.val := ij
  unfold gapsFrom
  omega

theorem gapsFrom_room {S : Finset (Fin (n-d))} (hS : S.card = d) : gapRoom (gapsFrom hS) n := by
  intro i
  have hi := i.isLt
  have hv := (S.orderIsoOfFin hS i).val.isLt
  unfold gapsFrom
  omega

theorem gapsFrom_inj {S T : Finset (Fin (n-d))} (hS : S.card = d) (hT : T.card = d)
    (eq : gapsFrom hS = gapsFrom hT) : S = T := by
  have h (i : Fin d) : (S.orderIsoOfFin hS i).val = (T.orderIsoOfFin hT i).val := by
    apply Fin.ext
    exact Nat.add_right_cancel (congrFun eq i)
  ext x
  constructor
  · intro hx
    let u : S := ⟨x,hx⟩
    let j := (S.orderIsoOfFin hS).symm u
    have e : (S.orderIsoOfFin hS j).val = x :=
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply u)
    rw [← e,h]
    exact (T.orderIsoOfFin hT j).property
  · intro hx
    let u : T := ⟨x,hx⟩
    let j := (T.orderIsoOfFin hT).symm u
    have e : (T.orderIsoOfFin hT j).val = x :=
      congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply u)
    rw [← e,← h]
    exact (S.orderIsoOfFin hS j).property

theorem gaps_mem_cells {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n) :
    gapSign k n ∈ cells605 (sampleForms d n) (sampleBounds d n) := by
  apply cells_mem.mpr
  exact ⟨⟨rootPoint (midGap k),gap_strict (midpoint_mem k) (residual_rootPoint _)⟩,gap_bounded sep room⟩

theorem gap_average_lower (d n : ℕ) (dp : 1 ≤ d) (space : 2*d ≤ n) :
    (d:ℝ)*(n-d).choose d / (n-1).choose d ≤ avg605 (sampleForms d n) (sampleBounds d n) := by
  let index := gapSubsets d n
  let g (S : index) := gapsFrom (Finset.mem_powersetCard.mp S.property).2
  let label (S : index) := gapSign (g S) n
  have sep (S : index) : disjointGaps (g S) := gapsFrom_sep _
  have room (S : index) : gapRoom (g S) n := gapsFrom_room _
  have inj : Function.Injective label := by
    intro S T h
    apply Subtype.ext
    exact gapsFrom_inj _ _ (gapSign_inj (sep S) (sep T) (room S) (room T) h)
  let I := (Finset.univ : Finset index).image label
  have ic : I.card = (n-d).choose d := by
    change (Finset.univ.image label).card = _
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    unfold index gapSubsets
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  have sub : I ⊆ cells605 (sampleForms d n) (sampleBounds d n) := by
    intro s hs
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hs
    exact gaps_mem_cells (sep S) (room S)
  have integral (s : Fin n → Bool) (hs : s ∈ I) :
      diam605 (region605 (sampleForms d n) (sampleBounds d n) s) = d := by
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hs
    rw [region_eq]
    exact gap_diameter (sep S) (room S)
  have numerator :
      (d:ℝ)*(n-d).choose d ≤
        ∑ s ∈ cells605 (sampleForms d n) (sampleBounds d n),
          (diam605 (region605 (sampleForms d n) (sampleBounds d n) s):ℝ) := by
    calc
      (d:ℝ)*(n-d).choose d = ∑ _s ∈ I, (d:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,ic,mul_comm]
      _ = ∑ s ∈ I, (diam605 (region605 (sampleForms d n) (sampleBounds d n) s):ℝ) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [integral s hs]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
  rw [avg605,table_count n d dp (by omega) _ _ (sample_simple dp)]
  exact div_le_div_of_nonneg_right numerator (Nat.cast_nonneg _)

end Arrangement
