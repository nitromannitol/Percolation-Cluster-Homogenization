import PercolationClusterHomogenization.Proofs.Regularity.ComponentGlobalHarmonic
import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousLiftError
import PercolationClusterHomogenization.Proofs.Regularity.PolynomialLinearCoefficients

/-!
# Linear lifts from global lifts of homogeneous polynomials
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation MvPolynomial

variable {d : ℕ}

/-- Choosing global harmonic lifts on a finite basis gives a linear lift controlled by the
scaled coefficient norm. Its constant is uniform over configurations and start radii. -/
theorem exists_linearHomogeneousClusterLift (j : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ω : Configuration d} (C : OpenComponent ω) (X δ : ℝ), 0 < X →
      (∀ p : homogeneousHarmonicPolynomials d j, ∃ u ∈ componentGlobalHarmonic C,
        ∀ r, X ≤ r → componentBallL2 C 0 r (u - restrictContinuumPolynomial C p.val) ≤
          A * (1 + ‖continuumScaledCoefficients j p.val 1‖) * r ^ ((j : ℝ) - δ)) →
      ∃ H : homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C,
        ∀ (p : homogeneousHarmonicPolynomials d j) (r : ℝ), X ≤ r →
          componentBallL2 C 0 r ((H p).val - restrictContinuumPolynomial C p.val) ≤
            K * r ^ (-δ) * ‖continuumScaledCoefficients j p.val r‖ := by
  classical
  let V := homogeneousHarmonicPolynomials d j
  let b := Module.finBasis ℝ V
  have hDegree : V ≤ restrictTotalDegree (Fin d) ℝ j := by
    intro p hp
    rw [mem_restrictTotalDegree]
    have hpH := ((mem_homogeneousHarmonicPolynomials j p).1 hp).1
    by_cases hz : p = 0
    · simp [hz]
    · exact (hpH.totalDegree hz).le
  let encode := (continuumUnitCoefficients d j).comp (Submodule.inclusion hDegree)
  have hInjective : Function.Injective encode :=
    (continuumUnitCoefficients_injective d j).comp (Submodule.inclusion_injective hDegree)
  let cost (i : Fin (Module.finrank ℝ V)) := A * (1 + ‖encode (b i)‖)
  have hcost (i : Fin (Module.finrank ℝ V)) : 0 ≤ cost i := by dsimp only [cost]; positivity
  obtain ⟨K, hK, hLinear⟩ := exists_linear_lift_le_of_basis b encode hInjective cost hcost
  refine ⟨K, hK, ?_⟩
  intro ω C X δ hX hApprox
  choose u hu hError using fun i => hApprox (b i)
  let P := (restrictContinuumPolynomialLinear C).comp V.subtype
  let e (r : ℝ) := r ^ ((j : ℝ) - δ)
  let u' (i : Fin (Module.finrank ℝ V)) : componentGlobalHarmonic C := ⟨u i, hu i⟩
  obtain ⟨H, hH⟩ := hLinear (componentBallSeminorm C 0) (fun r a g => by
    simp only [componentBallSeminorm_apply, componentBallL2_smul]) P (componentGlobalHarmonic C)
    X e (fun r hr => Real.rpow_nonneg (hX.trans_le hr).le _) u'
    (fun i r hr => hError i r hr)
  refine ⟨H, fun p r hr => ?_⟩
  have h := hH p r hr
  rw [mul_assoc] at h
  change componentBallL2 C 0 r ((H p).val - restrictContinuumPolynomial C p.val) ≤
    K * (r ^ ((j : ℝ) - δ) * ‖continuumScaledCoefficients j p.val 1‖) at h
  rw [rpow_sub_mul_norm_unitCoefficients j p (hX.trans_le hr), ← mul_assoc] at h
  exact h

end Rigidity.Proofs.Regularity
