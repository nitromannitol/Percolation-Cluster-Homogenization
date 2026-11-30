import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousLiftError
import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousLiftExtension
import PercolationClusterHomogenization.Proofs.Regularity.LiftNormComparison

/-!
# Relative errors and growth of harmonic polynomial lifts on an open component
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- The sum of the homogeneous lifts, viewed as a linear map to the functions on the component. -/
noncomputable def componentPolynomialLift (C : OpenComponent ω) (k : ℕ)
    (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C) :
    harmonicPolynomials d k →ₗ[ℝ] (C → ℝ) :=
  harmonicPolynomialLift d k (fun j => (componentGlobalHarmonic C).subtype.comp (H j))

/-- The image of the polynomial lift consists of globally harmonic functions. -/
theorem componentPolynomialLift_mem_globalHarmonic (C : OpenComponent ω) (k : ℕ)
    (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
    (p : harmonicPolynomials d k) :
    componentPolynomialLift C k H p ∈ componentGlobalHarmonic C := by
  simp only [componentPolynomialLift, harmonicPolynomialLift, LinearMap.sum_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]
  exact Submodule.sum_mem _ fun j _ => (H j (harmonicHomogeneousComponent d k j p)).property

/-- The homogeneous error bounds imply the relative polynomial error in the counting norm. -/
theorem exists_componentPolynomialLift_error_le [NeZero d] (k : ℕ)
    (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ω : Configuration d} (C : OpenComponent ω)
      (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
      {r δ : ℝ}, 0 < r →
      (∀ j ≤ k, ∀ q : homogeneousHarmonicPolynomials d j,
        componentBallL2 C 0 r ((H j q).val - restrictContinuumPolynomial C q.val) ≤
          K j * r ^ (-δ) * ‖continuumScaledCoefficients j q.val r‖) →
      ∀ p : harmonicPolynomials d k,
        componentBallL2 C 0 r (componentPolynomialLift C k H p - restrictContinuumPolynomial C p.val) ≤
          B * r ^ (-δ) * continuumBallSeminorm 0 r (continuumPolynomial p.val) := by
  obtain ⟨L, hL, hCoef⟩ := exists_continuumScaledCoefficients_le (d := d) k
  let A := ∑ j ∈ range (k + 1), K j
  have hA : 0 ≤ A := sum_nonneg fun j _ => hK j
  refine ⟨A * L, mul_nonneg hA hL.le, ?_⟩
  intro ω C H r δ hr hErr p
  have h := harmonicPolynomialLift_error_le (componentBallSeminorm C 0)
    (restrictContinuumPolynomialLinear C) (fun j => (componentGlobalHarmonic C).subtype.comp (H j))
    k K hK hr (by intro j hj q; exact hErr j hj q) p
  have hp := ((mem_harmonicPolynomials k p.val).1 p.property).1
  calc
    _ ≤ A * r ^ (-δ) * ‖continuumScaledCoefficients k p.val r‖ := h
    _ ≤ A * r ^ (-δ) * (L * continuumBallSeminorm 0 r (continuumPolynomial p.val)) :=
      mul_le_mul_of_nonneg_left (hCoef p.val hp r hr) (mul_nonneg hA (Real.rpow_nonneg hr.le _))
    _ = _ := by ring

/-- A uniform relative lifting error and polynomial sampling give comparison with the continuum
norm and degree-`k` growth of lifted polynomials beyond a deterministic multiple of the input
scale. -/
theorem exists_componentPolynomialLift_norm_growth [NeZero d] (k : ℕ)
    {L δ CU CL : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hCU : 0 ≤ CU) (hCL : 0 < CL) :
    ∃ B U V G : ℝ, 1 ≤ B ∧ 0 < U ∧ 0 < V ∧ 0 < G ∧
      ∀ {ω : Configuration d} (C : OpenComponent ω)
        (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
        (X : ℝ), 1 ≤ X →
        let N := clusterBallVolumeL2 C
        let A := fun r (p : harmonicPolynomials d k) =>
          continuumBallSeminorm 0 r (continuumPolynomial p.val)
        (∀ r p, X ≤ r → N r (restrictContinuumPolynomial C p.val) ≤ CU * A r p) →
        (∀ r p, X ≤ r → A r p ≤ CL * N r (restrictContinuumPolynomial C p.val)) →
        (∀ r p, X ≤ r → N r (componentPolynomialLift C k H p - restrictContinuumPolynomial C p.val) ≤
          L * r ^ (-δ) * A r p) →
        (∀ r p, B * X ≤ r → N r (componentPolynomialLift C k H p) ≤ U * A r p ∧
          A r p ≤ V * N r (componentPolynomialLift C k H p)) ∧
        (∀ r s p, B * X ≤ r → r ≤ s →
          N s (componentPolynomialLift C k H p) ≤ G * (s / r) ^ k *
            N r (componentPolynomialLift C k H p)) := by
  obtain ⟨D, hD, hGrowth⟩ := exists_continuumBallSeminorm_polynomial_growth (d := d) k
  obtain ⟨B, hB, hNorm⟩ := exists_lift_norm_comparison (L := L) hL hCU hCL hδ
  let U := CU + L + 1
  let V := 2 * CL
  let G := U * D * V
  have hU : 0 < U := by dsimp [U]; linarith
  have hV : 0 < V := by positivity
  refine ⟨B, U, V, G, hB, hU, hV, by positivity, ?_⟩
  intro ω C H X hX N A hUpper hLower hErr
  let N' := clusterBallVolumeSeminorm C
  have hN (r : ℝ) (hr : X ≤ r) (u : C → ℝ) : N' r u = N r u :=
    clusterBallVolumeSeminorm_apply C (zero_le_one.trans (hX.trans hr)) u
  have hCompare := hNorm N' A (fun p => restrictContinuumPolynomial C p.val)
    (componentPolynomialLift C k H) X hX (fun r p _ => apply_nonneg _ _)
    (fun r p hr => by rw [hN r hr]; exact hUpper r p hr)
    (fun r p hr => by rw [hN r hr]; exact hLower r p hr)
    (fun r p hr => by rw [hN r hr]; exact hErr r p hr)
  have hXBX : X ≤ B * X := le_mul_of_one_le_left (zero_le_one.trans hX) hB
  have hC (r : ℝ) (p : harmonicPolynomials d k) (hr : B * X ≤ r) :
      N' r (componentPolynomialLift C k H p) ≤ U * A r p ∧
        A r p ≤ V * N' r (componentPolynomialLift C k H p) := by
    obtain ⟨hu, hv⟩ := hCompare r p hr
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by dsimp [U]; linarith)
      (apply_nonneg _ _)), hv⟩
  constructor
  · intro r p hr
    rw [← hN r (hXBX.trans hr)]
    exact hC r p hr
  · intro r s p hr hrs
    rw [← hN r (hXBX.trans hr), ← hN s ((hXBX.trans hr).trans hrs)]
    have hXpos : 0 < B * X := by positivity
    exact lift_norm_growth N' A (componentPolynomialLift C k H) k hXpos hU.le hD.le hC
      (fun t T q ht hts => hGrowth q.val ((mem_harmonicPolynomials k _).1 q.property).1
        t T (hXpos.trans_le ht) hts) r s p hr hrs

end Rigidity.Proofs.Regularity
