import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Sobolev inequality for supported tests

The smooth Sobolev inequality restricts to the domain containing the support.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal NNReal

/-- The smooth Sobolev inequality, with both norms restricted to the test domain. -/
theorem TestFunction.eLpNorm_le_fderiv {d : ℕ} {U : Set (Point d)}
    (φ : TestFunction U) (hU : Bornology.IsBounded U) {p q : ℝ≥0}
    (hp : 1 ≤ p) (hpd : p < d)
    (hpq : (p : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    eLpNorm φ.val q (volume.restrict U) ≤
      eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure (Point d)) U p q *
        eLpNorm (fderiv ℝ φ.val) p (volume.restrict U) := by
  have hf : φ.val.support ⊆ U := (subset_tsupport φ.val).trans φ.supported
  have hdf : (fderiv ℝ φ.val).support ⊆ U := (support_fderiv_subset ℝ).trans φ.supported
  rw [eLpNorm_restrict_eq_of_support_subset (p := (q : ℝ≥0∞)) (f := φ.val) hf,
    eLpNorm_restrict_eq_of_support_subset (p := (p : ℝ≥0∞)) (f := fderiv ℝ φ.val) hdf]
  apply eLpNorm_le_eLpNorm_fderiv_of_le volume (φ.smooth.of_le (by simp)) hf hp
  · simpa only [Point, Module.finrank_pi, Fintype.card_fin] using hpd
  · simpa only [Point, Module.finrank_pi, Fintype.card_fin, NNReal.coe_inv] using hpq
  · exact hU

end PercolationClusterHomogenization.Continuum
