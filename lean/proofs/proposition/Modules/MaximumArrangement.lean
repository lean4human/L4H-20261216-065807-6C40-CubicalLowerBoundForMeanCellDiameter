import SampleArrangement

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

theorem maximum_of_uniform {d n B : ℕ} (dp : 0 < d)
    (uniform : ∀ (a : Forms605 d n) (b : Fin n → ℝ), simple605 a b → avg605 a b ≤ (B:ℝ)) :
    ∃ u : ℝ, maximum605 d n u := by
  let F := {u : ℝ | ∃ (a : Forms605 d n) (b : Fin n → ℝ),
    simple605 a b ∧ avg605 a b = u}
  have nf : F.Nonempty := ⟨avg605 (sampleForms d n) (sampleBounds d n),
    sampleForms d n,sampleBounds d n,sample_simple dp,rfl⟩
  let I := (2:ℕ)^n
  let D : Finset ℝ := ((Finset.range (B*I+1)).product (Finset.range (I+1))).image
    (fun p : ℕ × ℕ => (p.1:ℝ)/(p.2:ℝ))
  have boundD : F ⊆ (↑D : Set ℝ) := by
    rintro u ⟨a,b,hs,eq⟩
    let count := (cells605 a b).card
    let sum := ∑ s ∈ cells605 a b, diam605 (region605 a b s)
    have countI : count ≤ I := by
      refine (Finset.card_le_univ _).trans_eq ?_
      simp [I]
    have ave : (sum:ℝ)/(count:ℝ) = avg605 a b := by
      simp [sum,count,avg605]
    have valid (m : ℕ) (hm : m ≤ B*I) (j : ℕ) (hj : j ≤ I) :
        (m:ℝ)/(j:ℝ) ∈ D :=
      Finset.mem_image.mpr ⟨(m,j),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,rfl⟩
    rw [← eq,← ave]
    by_cases zero : count = 0
    · simpa only [zero,Nat.cast_zero,div_zero,Finset.mem_coe] using
        valid 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    · have cp : 0 < (count:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      have h := (div_le_iff₀ cp).mp (ave ▸ (show (sum:ℝ)/(count:ℝ) ≤ B by rw [ave]; exact uniform a b hs))
      have sb : sum ≤ B*count := by exact_mod_cast h
      exact valid _ (sb.trans (Nat.mul_le_mul_left _ countI)) _ countI
  have finite : F.Finite := (Finset.finite_toSet D).subset boundD
  have fn : finite.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := nf
    exact ⟨x,(Set.Finite.mem_toFinset _).mpr hx⟩
  obtain ⟨u,hu,top⟩ := Finset.exists_max_image finite.toFinset id fn
  have huF : u ∈ F := (Set.Finite.mem_toFinset finite).mp hu
  refine ⟨u,?_,huF⟩
  intro a b hs
  exact top _ ((Set.Finite.mem_toFinset _).mpr ⟨a,b,hs,rfl⟩)

end Arrangement
