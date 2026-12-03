import PercolationClusterHomogenization.Proofs.Continuum.AxisCubeGehringBridge
import PercolationClusterHomogenization.Proofs.Continuum.AxisCubeRawReverseHolder
import PercolationClusterHomogenization.Proofs.Continuum.CubeMeyersFromGehring

/-!
# The zero-trace scalar cube Meyers estimate
-/

namespace PercolationClusterHomogenization.Continuum

/-- Unit scalar divergence-form equations on triadic cubes satisfy the Meyers estimate. -/
theorem cubeDivergenceMeyers_of_two_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 2 < t) :
    CubeDivergenceMeyers d 1 t := by
  obtain ⟨A, B, hA, hB, hrh⟩ :=
    exists_gehringRH_of_raw_axisCube_bound d hd (exists_axisCube_raw_reverse_holder d hd)
  exact cubeDivergenceMeyers_of_gehringRH hd ht hA hB hrh

end PercolationClusterHomogenization.Continuum
