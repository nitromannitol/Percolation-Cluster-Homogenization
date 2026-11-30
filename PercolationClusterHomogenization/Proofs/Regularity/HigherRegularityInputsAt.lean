import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumNorm
import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicRegularity

/-!
# Deterministic inputs for higher-order regularity
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation MvPolynomial Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- Sampling density in origin balls and quadratically local triadic cubes. -/
def PolynomialSamplingDensity (C : OpenComponent ω) (X κ κ₀ : ℝ) : Prop :=
  (∀ r : ℝ, X ≤ r → κ₀ * r ^ d ≤ (componentEuclideanBall C 0 r).card) ∧
  ∀ (m : ℕ) (j : Vertex d), X ≤ (3 : ℝ) ^ m →
    (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
      (latticeEuclideanEmbedding (0 : Vertex d)) < ((3 : ℝ) ^ m) ^ 2) →
    κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C 0 (((3 : ℝ) ^ m) ^ 2) m j).card

/-- The excess decay for continuum polynomials at a fixed minimal scale and degree. -/
def MesoscopicContinuumPolynomialDecayAt (C : OpenComponent ω) (k : ℕ) (X K α : ℝ) : Prop :=
  ∀ (R : ℝ), 2 * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
    let E (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
    ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
      E r ≤ K * (r / R) ^ (k + 1) * E R + K * r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u

/-- Local harmonic approximants of a homogeneous harmonic polynomial, with a bound given
by its unit coefficients. -/
def LocalHomogeneousPolynomialLiftsAt (C : OpenComponent ω) (k : ℕ) (X A δ : ℝ) : Prop :=
  ∀ (f : MvPolynomial (Fin d) ℝ), f.IsHomogeneous k → polynomialLaplacian f = 0 →
    ∀ r : ℝ, X ≤ r → ∃ v : C → ℝ, IsHarmonicInBall C r v ∧
      componentBallL2 C 0 r (v - restrictContinuumPolynomial C f) ≤
        A * (1 + ‖continuumScaledCoefficients k f 1‖) * r ^ ((k : ℝ) - δ)

end Rigidity.Proofs.Regularity
