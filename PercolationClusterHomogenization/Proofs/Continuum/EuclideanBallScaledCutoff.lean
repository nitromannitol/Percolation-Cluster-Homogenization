import PercolationClusterHomogenization.Proofs.Continuum.EuclideanBallCutoff
import PercolationClusterHomogenization.Proofs.Continuum.CubeExteriorDensity

/-!
# Cutoffs for Euclidean balls

A rescaled smooth cutoff has compact support in a ball and derivatives bounded by its inverse radius.
-/

namespace PercolationClusterHomogenization.Continuum

open Set
open scoped ContDiff

noncomputable section

/-- Smooth cutoffs of Euclidean balls with a dimension-dependent derivative bound. -/
theorem exists_euclideanBall_cutoff (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Point d) (r : ℝ), 0 < r →
      ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ euclideanBall z (r / 2), η x = 1) ∧
        tsupport η ⊆ euclideanBall z r ∧
        ∀ i x, |partialDeriv i η x| ≤ C / r := by
  classical
  let e : Point d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  obtain ⟨C, φ, hC, hφ, hφc, hφrange, hφone, hφsupport, hφderiv⟩ :=
    exists_euclidean_unit_cutoff d
  refine ⟨C * ‖e.toContinuousLinearMap‖, mul_nonneg hC (norm_nonneg _), ?_⟩
  intro z r hr
  let A : Point d ≃ₜ EuclideanSpace ℝ (Fin d) :=
    e.toHomeomorph.trans ((Homeomorph.subRight (e z)).trans
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero (ne_of_gt hr))))
  have hA (x : Point d) : A x = r⁻¹ • (e x - e z) := rfl
  let η : Point d → ℝ := φ ∘ A
  have hAdiff : ContDiff ℝ ∞ (fun x : Point d => r⁻¹ • (e x - e z)) :=
    (e.contDiff.sub contDiff_const).const_smul r⁻¹
  have hAnorm (x : Point d) : ‖A x‖ = ‖e x - e z‖ / r := by
    rw [hA, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv]
    ring
  refine ⟨η, ?_, hφc.comp_homeomorph A, ?_, ?_, ?_, ?_⟩
  · exact hφ.comp hAdiff
  · intro x
    exact hφrange (A x)
  · intro x hx
    apply hφone
    have hx' : ‖e x - e z‖ < r / 2 := by
      simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, e] using hx
    simp only [Metric.mem_ball, dist_zero_right, hAnorm]
    apply (div_lt_iff₀ hr).2
    linarith
  · intro x hx
    have hx' : A x ∈ Metric.closedBall 0 (3 / 4 : ℝ) := hφsupport (by
      simpa [η, tsupport_comp_eq_preimage] using hx)
    have hbound : ‖e x - e z‖ / r ≤ 3 / 4 := by
      simpa [Metric.mem_closedBall, dist_zero_right, hAnorm] using hx'
    have : ‖e x - e z‖ < r := by
      have := (div_le_iff₀ hr).1 hbound
      linarith
    simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, e] using this
  · intro i x
    have hderiv : HasFDerivAt (fun x : Point d => r⁻¹ • (e x - e z))
        (r⁻¹ • e.toContinuousLinearMap) x :=
      (e.toContinuousLinearMap.hasFDerivAt.sub_const (e z)).const_smul r⁻¹
    have hchain := (hφ.differentiable (by simp) (A x)).hasFDerivAt.comp x hderiv
    have hderiv_eq : fderiv ℝ η x =
        (fderiv ℝ φ (A x)).comp (r⁻¹ • e.toContinuousLinearMap) := by
      exact hchain.fderiv
    calc
      |partialDeriv i η x| = ‖(fderiv ℝ φ (A x)) (r⁻¹ • e (Pi.single i 1))‖ := by
        simp [partialDeriv, hderiv_eq, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ φ (A x)‖ * ‖r⁻¹ • e (Pi.single i 1)‖ :=
        (fderiv ℝ φ (A x)).le_opNorm _
      _ ≤ C * (r⁻¹ * ‖e.toContinuousLinearMap‖) := by
        gcongr
        · exact hφderiv _
        · calc
            ‖r⁻¹ • e (Pi.single i 1)‖ = r⁻¹ * ‖e (Pi.single i 1)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
            _ ≤ r⁻¹ * ‖e.toContinuousLinearMap‖ := by
              gcongr
              simpa [Pi.norm_single] using e.toContinuousLinearMap.le_opNorm (Pi.single i (1 : ℝ))
      _ = C * ‖e.toContinuousLinearMap‖ / r := by ring

end
end PercolationClusterHomogenization.Continuum
