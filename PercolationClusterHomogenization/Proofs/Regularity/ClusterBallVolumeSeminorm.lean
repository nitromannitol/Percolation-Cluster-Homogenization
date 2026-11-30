import PercolationClusterHomogenization.Proofs.Regularity.ContinuumBallExcess
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZero
import PercolationClusterHomogenization.Proofs.Regularity.SinglePolynomial

/-!
# Cluster ball seminorms normalized by the ambient volume
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- The cluster-ball seminorm with the ambient-volume normalization. -/
noncomputable def clusterBallVolumeSeminorm (C : OpenComponent ω) (r : ℝ) :
    AddGroupSeminorm (C → ℝ) :=
  let N := componentBallSeminorm C 0 r
  let a := Real.sqrt (((componentEuclideanBall C 0 r).card : ℝ) / r ^ d)
  { toFun := fun f => a * N f
    map_zero' := by rw [map_zero, mul_zero]
    add_le' := fun f g => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (map_add_le_add N f g) (Real.sqrt_nonneg _)
    neg' := fun f => by rw [map_neg_eq_map] }

@[simp] theorem clusterBallVolumeSeminorm_apply (C : OpenComponent ω) {r : ℝ} (hr : 0 ≤ r)
    (f : C → ℝ) : clusterBallVolumeSeminorm C r f = clusterBallVolumeL2 C r f := by
  change Real.sqrt (((componentEuclideanBall C 0 r).card : ℝ) / r ^ d) *
      componentBallSeminorm C 0 r f = _
  rw [clusterBallVolumeL2_eq C hr, componentBallSeminorm_apply]

/-- The ambient-volume seminorm has exactly the volume factor between concentric balls. -/
theorem radiusMonotone_clusterBallVolumeSeminorm (C : OpenComponent ω) {X R : ℝ} (hX : 0 < X) :
    RadiusMonotone (clusterBallVolumeSeminorm C) X R 1 ((d : ℝ) / 2) := by
  intro f r s hr hrs _
  have hr₀ := hX.trans_le hr
  have hs₀ := hr₀.trans_le hrs
  rw [clusterBallVolumeSeminorm_apply C hr₀.le, clusterBallVolumeSeminorm_apply C hs₀.le, one_mul,
    rpow_half_eq_sqrt (div_nonneg hs₀.le hr₀.le)]
  exact clusterBallVolumeL2_le_sqrt_mul C hr₀ hrs f

end Rigidity.Proofs.Regularity
