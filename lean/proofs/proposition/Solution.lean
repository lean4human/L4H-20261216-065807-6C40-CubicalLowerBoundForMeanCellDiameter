import Target
import GapCount
import MaximumArrangement
import PolyhedralDiameter

theorem wishpool_solution : wishpool_target_prop := by
  intro d n dp space
  obtain ⟨u,maximal⟩ := Arrangement.maximum_of_uniform (n := n) (B := 2^n) dp
    (fun a b _ => by simpa only [Nat.cast_pow,Nat.cast_ofNat] using Arrangement.avg_uniform a b)
  refine ⟨u,maximal,(Arrangement.gap_average_lower d n dp space).trans ?_⟩
  exact maximal.1 _ _ (Arrangement.sample_simple dp)
