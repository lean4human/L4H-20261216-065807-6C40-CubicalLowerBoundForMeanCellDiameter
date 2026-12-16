import CellPerturbation

namespace Arrangement

open Set Finset
open scoped Classical

variable {d n : ℕ}

noncomputable def activeAt (a : Forms605 d n) (b : Fin n → ℝ)
    (x : E605 d) : Fin n → Bool := fun j => decide (a j x = b j)

theorem activeAt_injective (a : Forms605 d n) (b : Fin n → ℝ) :
    Function.Injective (fun x : {x // vertex605 (closedCell a b) x} => activeAt a b x.val) := by
  intro x y active
  apply Subtype.ext
  let v := y.val-x.val
  have vanishes (j : Fin n) (h : a j x.val = b j) : a j v = 0 := by
    have eq := congrFun active j
    have hy : a j y.val = b j := by simpa [activeAt,h,eq_comm] using eq
    dsimp only [v]
    rw [map_sub,hy,h,sub_self]
  obtain ⟨e,ep,small⟩ := near_closed x.property.1 vanishes
  have pos : 0 < e/2 := by linarith
  have tiny : |e/2| < e := by rw [abs_of_pos pos]; linarith
  have eq := x.property.2 _ (small (e/2) tiny) _ (small (-(e/2)) (by rwa [abs_neg])) (by module)
  have zero : (e:ℝ) • v = 0 := by
    have h := congrArg (fun u : E605 d => u - (x.val+(-(e/2)) • v)) eq
    calc
      e • v = (x.val+(e/2) • v)-(x.val+(-(e/2)) • v) := by module
      _ = 0 := by simpa only [sub_self] using h
  have vz : y.val-x.val = 0 := (smul_eq_zero.mp zero).resolve_left ep.ne'
  exact (sub_eq_zero.mp vz).symm

theorem edge605_symm {P : Set (E605 d)} {x y : E605 d} (h : edge605 P x y) :
    edge605 P y x := by
  obtain ⟨ne,L,Ly,large,line⟩ := h
  refine ⟨ne.symm,L,Ly.symm,fun z hz => (large z hz).trans_eq Ly.symm,?_⟩
  intro z hz eq
  obtain ⟨t,t0,t1,rfl⟩ := line z hz (eq.trans Ly)
  refine ⟨1-t, sub_nonneg.mpr t1,by linarith,?_⟩
  module

end Arrangement
