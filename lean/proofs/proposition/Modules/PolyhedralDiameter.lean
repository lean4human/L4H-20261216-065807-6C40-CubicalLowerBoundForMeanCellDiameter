import PolyhedralVertices
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace Arrangement

open Finset Set
open scoped Classical

variable {d n : ℕ}

theorem walk_of_steps {V : Type*} {G : SimpleGraph V} (w : ℕ → V) (r : ℕ)
    (step : ∀ i < r, G.Adj (w i) (w (i+1))) :
    Nonempty (G.Walk (w 0) (w r)) := by
  induction r with
  | zero => exact ⟨SimpleGraph.Walk.nil⟩
  | succ r ih =>
    obtain ⟨path⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    exact ⟨path.concat (step r (Nat.lt_succ_self _))⟩

theorem cell_diameter_bound (a : Forms605 d n) (b : Fin n → ℝ) :
    diam605 (closedCell a b) ≤ 2^n := by
  let P := closedCell a b
  let V := {x : E605 d // vertex605 P x}
  let G : SimpleGraph V := {
    Adj := fun x y => edge605 P x.val y.val
    symm := ⟨fun {x y} (h : edge605 P x.val y.val) => edge605_symm h⟩
    loopless := ⟨fun x (h : edge605 P x.val x.val) => h.1 rfl⟩ }
  let W : Set ℕ := {k : ℕ | ∀ x y, vertex605 P x → vertex605 P y →
    ∃ r : ℕ, r ≤ k ∧ ∃ w : ℕ → E605 d, w 0 = x ∧ w r = y ∧
      (∀ j ≤ r, vertex605 P (w j)) ∧ ∀ j < r, edge605 P (w j) (w (j+1))}
  change sInf W ≤ 2^n
  by_cases h : W.Nonempty
  · obtain ⟨k,hk⟩ := h
    apply Nat.sInf_le
    intro x y hx hy
    obtain ⟨r,_,w,w0,wr,wv,we⟩ := hk x y hx hy
    let z (i : ℕ) : V := if hi : i ≤ r then ⟨w i,wv i hi⟩ else ⟨y,hy⟩
    have step (i : ℕ) (hi : i < r) : G.Adj (z i) (z (i+1)) := by
      change edge605 P (z i).val (z (i+1)).val
      simpa only [z,dite_eq_left hi.le,dite_eq_left (Nat.succ_le_of_lt hi)] using we i hi
    obtain ⟨walk⟩ := walk_of_steps z r step
    classical
    let path := walk.bypass
    have simple := walk.bypass_isPath
    let _ : Fintype V := Fintype.ofInjective _ (activeAt_injective a b)
    have card_le : Fintype.card V ≤ 2^n := by
      have le := Fintype.card_le_of_injective _ (activeAt_injective a b)
      simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using le
    have length_le : path.length ≤ 2^n := (SimpleGraph.Walk.IsPath.length_lt simple).le.trans card_le
    refine ⟨path.length,length_le,fun i => (path.getVert i).val,?_,?_,?_,?_⟩
    · change (path.getVert 0).val = x
      rw [SimpleGraph.Walk.getVert_zero]
      simpa only [z,dite_eq_left (Nat.zero_le r)] using w0
    · change (path.getVert path.length).val = y
      rw [SimpleGraph.Walk.getVert_length]
      simpa only [z,dite_eq_left (le_refl r)] using wr
    · exact fun i _ => (path.getVert i).property
    · exact fun _ hi => path.adj_getVert_succ hi
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty]
    exact Nat.zero_le _

theorem avg_uniform (a : Forms605 d n) (b : Fin n → ℝ) :
    avg605 a b ≤ ((2:ℕ)^n : ℝ) := by
  let B : ℝ := ((2:ℕ)^n : ℝ)
  let S := cells605 a b
  change (∑ s ∈ S, (diam605 (region605 a b s):ℝ))/(S.card:ℝ) ≤ B
  by_cases h : S.card = 0
  · simp [h,B]
  · have cp : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ cp).mpr
    calc
      ∑ s ∈ S, (diam605 (region605 a b s):ℝ) ≤ ∑ _s ∈ S, B := by
        apply Finset.sum_le_sum
        intro s _
        rw [region_eq]
        dsimp [B]
        exact_mod_cast cell_diameter_bound (signed a s) (bounds b s)
      _ = B*(S.card:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end Arrangement
