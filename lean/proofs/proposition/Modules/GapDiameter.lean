import GapEdgeNecessity
import Mathlib.InformationTheory.Hamming

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

variable {d n : ℕ}

theorem hamming_single {s t : Fin d → Bool} (i : Fin d) (diff : s i ≠ t i)
    (same : ∀ j, j ≠ i → s j = t j) : hammingDist s t = 1 := by
  unfold hammingDist
  have e : (Finset.univ.filter fun j => s j ≠ t j) = {i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro h
      by_contra ne
      exact h (same j ne)
    · rintro rfl
      exact diff
  rw [e,Finset.card_singleton]

theorem update_hamming {s t : Fin d → Bool} (i : Fin d) (diff : s i ≠ t i) :
    hammingDist (Function.update s i (t i)) t + 1 = hammingDist s t := by
  unfold hammingDist
  have eq : (Finset.univ.filter (fun j => Function.update s i (t i) j ≠ t j)) =
      (Finset.univ.filter fun j => s j ≠ t j).erase i := by
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  rw [eq,Finset.card_erase_add_one]
  simp [diff]

theorem gap_path {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n)
    (s t : Fin d → Bool) :
    ∃ r : ℕ, r ≤ hammingDist s t ∧ ∃ w : ℕ → E605 d,
      w 0 = rootPoint (gapCorner k s) ∧ w r = rootPoint (gapCorner k t) ∧
      (∀ j ≤ r, vertex605 (gapCell k n) (w j)) ∧ ∀ j < r, edge605 (gapCell k n) (w j) (w (j+1)) := by
  let step := fun s : Fin d → Bool => rootPoint (gapCorner k s)
  generalize he : hammingDist s t = m
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases eq : s = t
    · subst s
      exact ⟨0,Nat.zero_le _,fun _ => step t,rfl,rfl,fun _ _ => corner_vertex sep room t,
        fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    · have ex : ∃ i, s i ≠ t i := by
        by_contra! no
        exact eq (funext no)
      obtain ⟨i,hi⟩ := ex
      let u := Function.update s i (t i)
      have hd : hammingDist u t+1 = m := (update_hamming i hi).trans he
      obtain ⟨r,hr,w,w0,wr,vertices,edges⟩ := ih (hammingDist u t) (by omega) u rfl
      let w' : ℕ → E605 d
        | 0 => step s
        | j+1 => w j
      have first : edge605 (gapCell k n) (step s) (step u) :=
        corner_edge sep room i (by simpa [u] using hi)
          (fun j hj => by simp [u,Function.update_of_ne hj])
      refine ⟨r+1,by omega,w',rfl,wr,?_,?_⟩
      · intro j hj
        cases j with
        | zero => exact corner_vertex sep room s
        | succ j => exact vertices j (by omega)
      · intro j hj
        cases j with
        | zero =>
          change edge605 (gapCell k n) (step s) (w 0)
          rwa [w0]
        | succ j => exact edges j (by omega)

theorem gap_diameter {k : Fin d → ℕ} (sep : disjointGaps k) (room : gapRoom k n) :
    diam605 (gapCell k n) = d := by
  let P := gapCell k n
  let K : Set ℕ := {m | ∀ x y, vertex605 P x → vertex605 P y →
    ∃ r : ℕ, r ≤ m ∧ ∃ w : ℕ → E605 d, w 0 = x ∧ w r = y ∧
      (∀ j ≤ r, vertex605 P (w j)) ∧ ∀ j < r, edge605 P (w j) (w (j+1))}
  have kd : d ∈ K := by
    intro x y hx hy
    obtain ⟨s,rfl⟩ := vertex_corner sep room hx
    obtain ⟨t,rfl⟩ := vertex_corner sep room hy
    obtain ⟨r,hr,w,hw⟩ := gap_path sep room s t
    exact ⟨r,hr.trans (by simpa using (hammingDist_le_card_fintype (x := s) (y := t))),w,hw⟩
  have lower (m : ℕ) (hm : m ∈ K) : d ≤ m := by
    let s : Fin d → Bool := fun _ => false
    let t : Fin d → Bool := fun _ => true
    obtain ⟨r,hr,w,w0,wr,wv,we⟩ := hm _ _ (corner_vertex sep room s) (corner_vertex sep room t)
    have existsLabel (j : ℕ) : ∃ v : Fin d → Bool, j ≤ r → w j = rootPoint (gapCorner k v) := by
      by_cases h : j ≤ r
      · obtain ⟨v,hv⟩ := vertex_corner sep room (wv j h)
        exact ⟨v,fun _ => hv⟩
      · exact ⟨s,fun h' => (h h').elim⟩
    choose label hl using existsLabel
    have s0 : label 0 = s := cornerPoint_injective sep ((hl 0 (Nat.zero_le r)).symm.trans w0)
    have tr : label r = t := cornerPoint_injective sep ((hl r le_rfl).symm.trans wr)
    have ed (j : ℕ) (hj : j < r) : hammingDist (label j) (label (j+1)) = 1 := by
      have edge := we j hj
      rw [hl j hj.le,hl (j+1) hj] at edge
      obtain ⟨i,di,sa⟩ := edge_only_one sep room edge
      exact hamming_single i di sa
    have reach (j : ℕ) (hj : j ≤ r) : hammingDist s (label j) ≤ j := by
      induction j with
      | zero => rw [s0,hammingDist_self]
      | succ j ih =>
        have tri := hammingDist_triangle s (label j) (label (j+1))
        rw [ed j hj] at tri
        have le := ih (by omega)
        omega
    have dd : hammingDist s t = d := by simp [hammingDist,s,t]
    rw [← dd,← tr]
    exact (reach r le_rfl).trans hr
  exact le_antisymm (Nat.sInf_le kd) (lower _ (Nat.sInf_mem ⟨d,kd⟩))

end Arrangement
