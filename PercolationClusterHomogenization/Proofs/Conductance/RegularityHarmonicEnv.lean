import PercolationClusterHomogenization.Proofs.Conductance.RegularityStatementEnv
import PercolationClusterHomogenization.Proofs.Regularity.ComponentGlobalHarmonic
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputsAt
import PercolationClusterHomogenization.Proofs.Regularity.PlanarCorrectorConstruction

/-!
# Harmonic functions on the open component with conductances

The weighted versions (`envComponentLaplacian`) of the notions of the deterministic part of
Theorem 2 that involve the operator: the subtraction rule, the space of globally harmonic
functions, harmonicity on a ball and the two inputs of the assembly (`HigherRegularityInputsAt`),
which are the unit definitions with `envComponentLaplacian a C` in place of `componentLaplacian C`.
-/

namespace Rigidity.Conductance

open Finset LatticeProb LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted operator of a difference. -/
theorem envComponentLaplacian_sub (a : Environment d lam) (C : OpenComponent (openEdges a))
    (f φ : C → ℝ) (z : C) :
    envComponentLaplacian a C (f - φ) z =
      envComponentLaplacian a C f z - envComponentLaplacian a C φ z := by
  unfold envComponentLaplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- Globally harmonic functions form a real submodule. -/
noncomputable def envComponentGlobalHarmonic (a : Environment d lam)
    (C : OpenComponent (openEdges a)) : Submodule ℝ (C → ℝ) where
  carrier := {u | ∀ x, envComponentLaplacian a C u x = 0}
  zero_mem' x := by simp [envComponentLaplacian]
  add_mem' {u v} hu hv x := by
    change envComponentLaplacian a C (u + v) x = 0
    rw [envComponentLaplacian_add, hu x, hv x, add_zero]
  smul_mem' c {u} hu x := by
    change envComponentLaplacian a C (c • u) x = 0
    rw [envComponentLaplacian_smul, hu x, mul_zero]

/-- Harmonicity on the cluster of the ball `B_R` around the origin. -/
def EnvHarmonicOnBall (a : Environment d lam) (C : OpenComponent (openEdges a)) (v : C → ℝ)
    (R : ℝ) : Prop :=
  ∀ x ∈ componentEuclideanBall C 0 R,
    (∀ y : C, (componentGraph C).Adj x y → y ∈ componentEuclideanBall C 0 R) →
      envComponentLaplacian a C v x = 0

/-- Harmonicity on a ball is inherited by smaller balls. -/
theorem EnvHarmonicOnBall.mono {a : Environment d lam} {C : OpenComponent (openEdges a)}
    {v : C → ℝ} {R R' : ℝ}
    (h : EnvHarmonicOnBall a C v R') (hRR : R ≤ R') : EnvHarmonicOnBall a C v R := by
  intro x hx hy
  have hsub : ∀ z : C, z ∈ componentEuclideanBall C 0 R → z ∈ componentEuclideanBall C 0 R' := by
    intro z hz
    rw [mem_componentEuclideanBall] at hz ⊢
    linarith
  exact h x (hsub x hx) fun y hxy => hsub y (hy y hxy)

/-- The difference of two functions harmonic on a ball is harmonic on it. -/
theorem EnvHarmonicOnBall.sub {a : Environment d lam} {C : OpenComponent (openEdges a)}
    {v v' : C → ℝ} {R : ℝ}
    (h : EnvHarmonicOnBall a C v R)
    (h' : EnvHarmonicOnBall a C v' R) : EnvHarmonicOnBall a C (v - v') R := by
  intro x hx hy
  rw [envComponentLaplacian_sub, h x hx hy, h' x hx hy, sub_zero]

/-- The excess decay for continuum polynomials at a fixed minimal scale and degree. -/
def EnvMesoscopicContinuumPolynomialDecayAt (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ) (X K α : ℝ) : Prop :=
  ∀ (R : ℝ), 2 * X ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall a C R u →
    let E (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
    ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
      E r ≤ K * (r / R) ^ (k + 1) * E R + K * r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u

/-- Local harmonic approximants of a homogeneous harmonic polynomial, with a bound given
by its unit coefficients. -/
def EnvLocalHomogeneousPolynomialLiftsAt (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ) (X A δ : ℝ) : Prop :=
  ∀ (f : MvPolynomial (Fin d) ℝ), f.IsHomogeneous k → polynomialLaplacian f = 0 →
    ∀ r : ℝ, X ≤ r → ∃ v : C → ℝ, IsEnvHarmonicInBall a C r v ∧
      componentBallL2 C 0 r (v - restrictContinuumPolynomial C f) ≤
        A * (1 + ‖continuumScaledCoefficients k f 1‖) * r ^ ((k : ℝ) - δ)

end Rigidity.Conductance
