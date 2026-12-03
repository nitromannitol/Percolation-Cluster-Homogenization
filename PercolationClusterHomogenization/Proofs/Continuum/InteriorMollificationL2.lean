import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollification

/-!
# Square integrals of translated functions

Tonelli's theorem and translation invariance compute the total mass of a
weighted family of translates.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

private theorem lintegral_weighted_translate {d : ℕ} {w g : Point d → ℝ≥0∞}
    (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, w y * g (x - y)) =
      (∫⁻ y, w y) * ∫⁻ x, g x := by
  have hmeas : Measurable (fun p : Point d × Point d => w p.2 * g (p.1 - p.2)) :=
    (hw.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc
    _ = ∫⁻ y, w y * ∫⁻ x, g (x - y) := by
      apply lintegral_congr
      intro y
      exact lintegral_const_mul (w y) (hg.comp (measurable_id.sub measurable_const))
    _ = ∫⁻ y, w y * ∫⁻ x, g x := by
      apply lintegral_congr
      intro y
      congr 1
      simpa only [sub_eq_add_neg] using
        (lintegral_add_right_eq_self (μ := (volume : Measure (Point d))) g (-y))
    _ = _ := lintegral_mul_const _ hw

/-- The integral of weighted translated squares is the kernel mass times the original square
integral of the zero extension. -/
theorem lintegral_interiorMollification_weighted_sq {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {f ρ : Point d → ℝ} (hf : Measurable f) (hρ : Measurable ρ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ y) *
      ENNReal.ofReal ((U.indicator f (x - y)) ^ 2)) =
      (∫⁻ y, ENNReal.ofReal (ρ y)) *
        ∫⁻ x, ENNReal.ofReal ((U.indicator f x) ^ 2) := by
  exact lintegral_weighted_translate hρ.ennreal_ofReal
    (((hf.indicator hU).pow_const 2).ennreal_ofReal)

end PercolationClusterHomogenization.Continuum
