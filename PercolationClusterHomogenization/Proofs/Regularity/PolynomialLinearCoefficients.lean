import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumNorm
import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallVolumeSeminorm
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Linear restrictions and coefficient encodings of polynomials
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation MvPolynomial

variable {d : ℕ} {ω : Configuration d}

/-- Polynomial evaluation at the vertices of a cluster, as a linear map. -/
noncomputable def restrictContinuumPolynomialLinear (C : OpenComponent ω) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] (C → ℝ) where
  toFun := restrictContinuumPolynomial C
  map_add' p q := by
    funext x
    simp [restrictContinuumPolynomial]
  map_smul' a p := by
    funext x
    simp [restrictContinuumPolynomial]

/-- The tensor-indexed coefficients on the unit ball form a linear encoding. -/
noncomputable def continuumUnitCoefficients (d k : ℕ) :
    restrictTotalDegree (Fin d) ℝ k →ₗ[ℝ] ((Fin d → Fin (k + 1)) → ℝ) where
  toFun p := continuumScaledCoefficients k p.val 1
  map_add' p q := by
    funext a
    simp [continuumScaledCoefficients]
  map_smul' c p := by
    funext a
    simp [continuumScaledCoefficients]

/-- The encoding by tensor-indexed coefficients is injective in bounded total degree. -/
theorem continuumUnitCoefficients_injective (d k : ℕ) :
    Function.Injective (continuumUnitCoefficients d k) := by
  intro p q h
  apply Subtype.ext
  apply MvPolynomial.funext
  intro x
  have he (p : restrictTotalDegree (Fin d) ℝ k) :
      tensorPolynomialEval (continuumUnitCoefficients d k p) x = eval x p.val := by
    have hp : p.val.totalDegree ≤ k := (mem_restrictTotalDegree (Fin d) k p.val).1 p.property
    change tensorPolynomialEval (fun a : Fin d → Fin (k + 1) =>
      coeff (tensorIndexExponent a) p.val * ∏ i, (1 : ℝ) ^ (a i : ℕ)) x = _
    simpa only [one_mul] using
      tensorPolynomialEval_rescaled_coeff (k := k) p.val
        (fun i => (degreeOf_le_totalDegree p.val i).trans hp) 1 x
  rw [← he p, h, he q]

/-- Absolute homogeneity of the ambient-volume cluster seminorm. -/
theorem clusterBallVolumeSeminorm_smul (C : OpenComponent ω) (r a : ℝ) (f : C → ℝ) :
    clusterBallVolumeSeminorm C r (a • f) = |a| * clusterBallVolumeSeminorm C r f := by
  change Real.sqrt (((componentEuclideanBall C 0 r).card : ℝ) / r ^ d) *
    componentBallSeminorm C 0 r (a • f) = |a| *
      (Real.sqrt (((componentEuclideanBall C 0 r).card : ℝ) / r ^ d) * componentBallSeminorm C 0 r f)
  rw [componentBallSeminorm_apply, componentBallSeminorm_apply, componentBallL2_smul]
  ring

end Rigidity.Proofs.Regularity
