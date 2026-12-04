import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Sobolev graphs of smooth functions

A smooth compactly supported function determines its coordinate weak derivatives on any
measurable open set.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

/-- The classical partial derivatives of a smooth compactly supported function form a weak
Sobolev graph. -/
noncomputable def smoothSobolevGraph {d : ℕ} (U : Set (Point d)) (hU : MeasurableSet U)
    (p : ℝ≥0∞) (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) : WeakW1 U p where
  value := f
  grad := fun i => partialDeriv i f
  value_memLp := (hf.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  grad_memLp := fun i =>
    (((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (Pi.single i 1))).mono_measure Measure.restrict_le_self
  weak_grad := by
    intro i φ
    have hd : Continuous (partialDeriv i φ.val) :=
      ((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    have hfd : Continuous (partialDeriv i f) :=
      ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    have h₁ : Integrable (fun x => f x * partialDeriv i φ.val x) :=
      (hf.continuous.mul hd).integrable_of_hasCompactSupport
        ((φ.compact.fderiv_apply ℝ (Pi.single i 1)).mul_left)
    have h₂ : Integrable (fun x => partialDeriv i f x * φ.val x) :=
      (hfd.mul φ.smooth.continuous).integrable_of_hasCompactSupport φ.compact.mul_left
    have h₃ : Integrable (fun x => f x * φ.val x) :=
      (hf.continuous.mul φ.smooth.continuous).integrable_of_hasCompactSupport φ.compact.mul_left
    refine ⟨h₁.integrableOn, h₂.integrableOn, ?_⟩
    have hs₁ : U.indicator (fun x => f x * partialDeriv i φ.val x) =
        (fun x => f x * partialDeriv i φ.val x) := by
      apply indicator_eq_self.mpr
      exact (subset_tsupport _).trans (tsupport_mul_subset_right.trans
        ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)).trans φ.supported))
    have hs₂ : U.indicator (fun x => partialDeriv i f x * φ.val x) =
        (fun x => partialDeriv i f x * φ.val x) := by
      apply indicator_eq_self.mpr
      exact (subset_tsupport _).trans (tsupport_mul_subset_right.trans φ.supported)
    rw [← integral_indicator hU, hs₁, ← integral_indicator hU, hs₂]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁ h₃
      (fun x _ => hf.differentiable (by simp) x)
      (fun x _ => φ.smooth.differentiable (by simp) x)

end PercolationClusterHomogenization.Continuum
