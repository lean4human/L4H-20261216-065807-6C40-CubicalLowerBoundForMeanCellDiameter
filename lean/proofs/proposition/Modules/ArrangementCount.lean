import Target
import ArrangementBases

namespace Arrangement

open Set Finset
open scoped Classical

theorem table_count (n : ℕ) :
    ∀ d, 1 ≤ d → d ≤ n → ∀ (a : Forms605 d n) (b : Fin n → ℝ),
      simple605 a b → (cells605 a b).card = (n-1).choose d := by
  induction n with
  | zero => intro d dp dn; omega
  | succ n ih =>
    intro d dp dn a b hs
    by_cases eq : d = n+1
    · subst d
      rw [square_arrangement_empty dp hs]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    · have dn' : d ≤ n := by omega
      let g := a 0
      let c := b 0
      let a' := Fin.tail a
      let b' := Fin.tail b
      have ha : withHead g a' = a := by
        funext i
        induction i using Fin.cases <;> rfl
      have hb : headBounds c b' = b := by
        funext i
        induction i using Fin.cases <;> rfl
      have hs' : simple605 (withHead g a') (headBounds c b') := by rwa [ha,hb]
      have gn : g ≠ 0 := hs.1 0
      have next_count := count_add_head (c := c) (simple_tail hs') dn' gn
      rw [ha,hb,ih d dp dn' a' b' (simple_tail hs')] at next_count
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have slice_eq : (sliceCells a' b' g c).card = (n-1).choose j := by
        cases j with
        | zero => simpa using section_one_count hs'
        | succ j =>
          obtain ⟨p,hp⟩ := anchor_exists g gn c
          rw [slice_eq_section gn hp]
          exact ih (j+1) (by omega) (by omega) _ _ (simple_section gn hp hs' (by omega) (by omega))
      rw [slice_eq] at next_count
      have pascal : n.choose (j+1) = (n-1).choose j + (n-1).choose (j+1) := by
        conv_lhs => rw [show n = (n-1)+1 by omega]
        exact Nat.choose_succ_succ' _ _
      have chosen : (n+1-1).choose (j+1) = (n-1).choose (j+1)+(n-1).choose j := by
        rw [Nat.add_sub_cancel,pascal,add_comm]
      exact next_count.trans chosen.symm

end Arrangement
