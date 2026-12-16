import PolynomialRegions

namespace Arrangement

open Polynomial Set Filter Topology Finset
open scoped Polynomial Classical BigOperators

variable {d n : ℕ}

def disjointGaps (k : Fin d → ℕ) : Prop :=
  ∀ i j, i < j → k i + 1 < k j

def gapRoom (k : Fin d → ℕ) (n : ℕ) : Prop := ∀ i, k i + 1 < n

def gapLeft (k : Fin d → ℕ) (i : Fin d) : ℝ := k i
def gapRight (k : Fin d → ℕ) (i : Fin d) : ℝ := (k i+1:ℕ)

noncomputable def midGap (k : Fin d → ℕ) (i : Fin d) : ℝ := (k i:ℝ)+1/2

theorem separated_box {k : Fin d → ℕ} (sep : disjointGaps k) {z : Fin d → ℝ}
    (hz : z ∈ box (gapLeft k) (gapRight k)) : Function.Injective z := by
  apply StrictMono.injective
  intro i j ij
  have h : gapRight k i < gapLeft k j := by unfold gapRight gapLeft; exact_mod_cast sep i j ij
  exact (hz i).2.trans_lt (h.trans_le (hz j).1)

theorem node_factor_sign {k : Fin d → ℕ} {z : Fin d → ℝ}
    (hz : z ∈ openBox (gapLeft k) (gapRight k)) (m : ℕ) (i : Fin d) :
    (if m ≤ k i then (m:ℝ)-z i < 0 else 0 < (m:ℝ)-z i) := by
  by_cases le : m ≤ k i
  · have h : (m:ℝ) ≤ gapLeft k i := by unfold gapLeft; exact_mod_cast le
    simp only [ite_eq_left le]
    linarith only [h,(hz i).1]
  · have h : gapRight k i ≤ (m:ℝ) := by unfold gapRight; exact_mod_cast (show k i+1 ≤ m by omega)
    simp only [ite_eq_right le]
    linarith only [h,(hz i).2]

theorem factors_compatible {k : Fin d → ℕ} {z : Fin d → ℝ}
    (hz : z ∈ openBox (gapLeft k) (gapRight k)) (m : ℕ) :
    ∃ a : ℝ, 0 < a ∧ (monicOfRoots z).eval (m:ℝ) =
        a*(monicOfRoots (midGap k)).eval (m:ℝ) := by
  have mid : midGap k ∈ openBox (gapLeft k) (gapRight k) := by
    intro i
    simp only [midGap,gapLeft,gapRight,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  have pos (i : Fin d) : 0 < ((m:ℝ)-z i)/((m:ℝ)-midGap k i) := by
    have h := node_factor_sign hz m i
    have g := node_factor_sign mid m i
    by_cases l : m ≤ k i
    · exact div_pos_of_neg_of_neg (by simpa [l] using h) (by simpa [l] using g)
    · exact div_pos (by simpa [l] using h) (by simpa [l] using g)
  have ne (i : Fin d) : (m:ℝ)-midGap k i ≠ 0 := by
    have g := node_factor_sign mid m i
    by_cases l : m ≤ k i
    · exact (show (m:ℝ)-midGap k i < 0 by simpa [l] using g).ne
    · exact (show 0 < (m:ℝ)-midGap k i by simpa [l] using g).ne'
  refine ⟨∏ i, ((m:ℝ)-z i)/((m:ℝ)-midGap k i), Finset.prod_pos (fun i _ => pos i),?_⟩
  rw [eval_monicOfRoots,eval_monicOfRoots,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => (div_mul_cancel₀ _ (ne i)).symm)

noncomputable def gapSign (k : Fin d → ℕ) (n : ℕ) : Fin n → Bool :=
  fun i => decide (0 < (monicOfRoots (midGap k)).eval (i.val:ℝ))

theorem gap_strict {k : Fin d → ℕ} {z : Fin d → ℝ} {x : E605 d}
    (hz : z ∈ openBox (gapLeft k) (gapRight k)) (hx : residual x = monicOfRoots z) :
    x ∈ strictCell (signed (sampleForms d n) (gapSign k n)) (bounds (sampleBounds d n) (gapSign k n)) := by
  intro i
  obtain ⟨a,ap,eq⟩ := factors_compatible hz i.val
  have mid : midGap k ∈ openBox (gapLeft k) (gapRight k) := by
    intro j
    simp only [midGap,gapLeft,gapRight,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  have ne : (monicOfRoots (midGap k)).eval (i.val:ℝ) ≠ 0 := by
    rw [eval_monicOfRoots]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have x := node_factor_sign mid i.val j
    by_cases h : i.val ≤ k j
    · exact (show (i.val:ℝ)-midGap k j < 0 by simpa [h] using x).ne
    · exact (show 0 < (i.val:ℝ)-midGap k j by simpa [h] using x).ne'
  have r := congrArg (fun p : ℝ[X] => p.eval (i.val:ℝ)) hx
  change (residual x).eval (i.val:ℝ) = _ at r
  rw [residual_eval,eq] at r
  change (signed (sampleForms d n) (gapSign k n)) i x < bounds (sampleBounds d n) (gapSign k n) i
  by_cases h : 0 < (monicOfRoots (midGap k)).eval (i.val:ℝ)
  · have hpos := mul_pos ap h
    simp [signed,bounds,gapSign,h]
    linarith only [hpos,r]
  · have hn := mul_neg_of_pos_of_neg ap ((le_of_not_gt h).lt_of_ne ne)
    simp [signed,bounds,gapSign,h]
    linarith only [hn,r]

end Arrangement
