import PercolationClusterHomogenization.Proofs.Regularity.PlanarCorrectorConstruction
import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Global classification from the local approximation rate

The growth condition and the local approximation with exponent `k + 1` force pointwise
convergence of the approximants on every fixed ball. Finite-dimensional spaces of
approximants are closed for the topology of pointwise convergence.
-/

namespace Rigidity.Proofs.Regularity

open Filter LatticeProb LatticeProb.Percolation
open scoped Topology

variable {d : ℕ} {ω : Configuration d}

/-- A function of order-`k` subpolynomial growth belongs to a finite-dimensional approximation
space if it has the order-`k+1` local approximation on every sufficiently large ball. -/
theorem mem_submodule_of_componentBallL2_approximation (C : OpenComponent ω) (k : ℕ)
    (Q : Submodule ℝ (C → ℝ)) [FiniteDimensional ℝ Q] (u : C → ℝ)
    (hu : componentL2Subpolynomial C k u) {X K : ℝ}
    (hApprox : ∀ R : ℝ, 2 * X ≤ R → ∃ w ∈ Q, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
      componentBallL2 C 0 r (u - w) ≤ K * (r / R) ^ (k + 1) * componentBallL2 C 0 R u) :
    u ∈ Q := by
  unfold componentL2Subpolynomial at hu
  choose! w hw hErr using hApprox
  have hpt (x : C) : Tendsto (fun R : ℝ => w R x) atTop (𝓝 (u x)) := by
    let r := max X
      (dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) + 1)
    have hXr : X ≤ r := le_max_left _ _
    have hx : x ∈ componentEuclideanBall C 0 r := by
      rw [mem_componentEuclideanBall]
      exact (lt_add_of_pos_right _ one_pos).trans_le (le_max_right _ _)
    let Kx := ((componentEuclideanBall C 0 r).card : ℝ) * K * r ^ (k + 1)
    have hlim : Tendsto (fun R : ℝ => Kx * ((R ^ (k + 1))⁻¹ * componentBallL2 C 0 R u))
        atTop (𝓝 0) := by
      have h := hu.const_mul Kx
      rwa [mul_zero] at h
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop (2 * r)] with R hR
    have hXR : 2 * X ≤ R := (mul_le_mul_of_nonneg_left hXr (by norm_num)).trans hR
    have hrR : r ≤ R / 2 := by linarith
    have h₁ := Rigidity.Proofs.S2.abs_le_card_mul_componentBallL2 C 0 r (u - w R) hx
    rw [Real.dist_eq, abs_sub_comm]
    calc
      _ ≤ ((componentEuclideanBall C 0 r).card : ℝ) * componentBallL2 C 0 r (u - w R) := h₁
      _ ≤ ((componentEuclideanBall C 0 r).card : ℝ) *
          (K * (r / R) ^ (k + 1) * componentBallL2 C 0 R u) :=
        mul_le_mul_of_nonneg_left (hErr R hXR r hXr hrR) (Nat.cast_nonneg _)
      _ = _ := by dsimp [Kx]; rw [div_pow, div_eq_mul_inv]; ring
  have hlim : Tendsto w atTop (𝓝 u) := tendsto_pi_nhds.2 hpt
  exact Q.closed_of_finiteDimensional.mem_of_tendsto hlim ((eventually_ge_atTop (2 * X)).mono hw)

/-- A mean-normalized polynomial bound controls the source growth limit. -/
theorem componentL2Subpolynomial_of_eventually_le_pow (C : OpenComponent ω) (k : ℕ)
    (u : C → ℝ) {K : ℝ}
    (hbound : ∀ᶠ R : ℝ in atTop, componentBallL2 C 0 R u ≤ K * R ^ k) :
    componentL2Subpolynomial C k u := by
  unfold componentL2Subpolynomial
  have hT : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul K
  refine squeeze_zero' ?_ ?_ hT
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun R hR =>
      mul_nonneg (inv_nonneg.2 (by positivity)) (componentBallL2_nonneg C 0 R u)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hbound] with R hR hboundR
    have hR₀ := zero_lt_one.trans_le hR
    calc
      _ ≤ (R ^ (k + 1))⁻¹ * (K * R ^ k) := mul_le_mul_of_nonneg_left hboundR (by positivity)
      _ = K / R := by rw [pow_succ]; field_simp


/-- A finite-dimensional space with the sharp local approximation and the matching growth
on larger balls is the space of globally harmonic functions with source growth. -/
theorem eq_harmonicGrowthSpace_of_localApproximation (C : OpenComponent ω) (k : ℕ)
    (Q : Submodule ℝ (C → ℝ)) [FiniteDimensional ℝ Q]
    {X K CG : ℝ}
    (hHarm : ∀ w ∈ Q, ∀ x : C, componentLaplacian C w x = 0)
    (hGrowth : ∀ w ∈ Q, ∀ R : ℝ, X ≤ R →
      componentBallL2 C 0 R w ≤ CG * (R / X) ^ k * componentBallL2 C 0 X w)
    (hApprox : ∀ R : ℝ, 2 * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
      ∃ w ∈ Q, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
        componentBallL2 C 0 r (u - w) ≤ K * (r / R) ^ (k + 1) * componentBallL2 C 0 R u) :
    Q = harmonicGrowthSpace C k := by
  ext w
  constructor
  · intro hw
    refine ⟨hHarm w hw, componentL2Subpolynomial_of_eventually_le_pow C k w
      (K := CG * componentBallL2 C 0 X w / X ^ k) ?_⟩
    filter_upwards [eventually_ge_atTop X] with R hR
    refine (hGrowth w hw R hR).trans_eq ?_
    rw [div_pow]
    ring
  · intro hw
    exact mem_submodule_of_componentBallL2_approximation C k Q w hw.2 fun R hR =>
      hApprox R hR w (fun x _ _ => hw.1 x)

end Rigidity.Proofs.Regularity
