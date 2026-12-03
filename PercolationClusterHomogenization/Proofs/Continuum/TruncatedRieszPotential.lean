import PercolationClusterHomogenization.Proofs.Continuum.YoungConvolutionVolume
import PercolationClusterHomogenization.Proofs.Continuum.TruncatedRieszKernelScaling

/-!
# Truncated Riesz potential

A positive convolution estimate for the truncated Riesz kernel.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The truncated Riesz potential satisfies Young's inequality for subcritical exponents. -/
theorem lintegral_truncatedRieszPotential_sq_le_of_exponents {d : ℕ} (hd : 0 < d)
    {q s : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hqs : 1 / q + 1 / s = 3 / 2) (hsub : ((d : ℝ) - 1) * s < d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (R : ℝ), 0 < R → ∀ G : Point d → ℝ≥0∞,
      Measurable G →
      (∫⁻ x, (∫⁻ y, G y * truncatedRieszKernel d R (x - y) ∂volume) ^ 2 ∂volume) ≤
        C * ENNReal.ofReal (R ^ (2 + (d : ℝ) - 2 * (d : ℝ) / q)) *
          (∫⁻ y, G y ^ q ∂volume) ^ (2 / q) := by
  have hs0 : 0 < s := by linarith
  have hs2s : 0 ≤ 2 / s := by positivity
  let K : ℝ≥0∞ := ∫⁻ x, truncatedRieszKernel d 1 x ^ s ∂volume
  refine ⟨K ^ (2 / s), ?_, ?_⟩
  · exact ENNReal.rpow_lt_top_of_nonneg hs2s
      (ne_of_lt (lintegral_truncatedRieszKernel_rpow_lt_top hd hs0 hsub))
  · intro R hR G hG
    have hexp : ((d : ℝ) - ((d : ℝ) - 1) * s) * (2 / s) =
        2 + (d : ℝ) - 2 * (d : ℝ) / q := by
      have hinv' : 1 / s = 3 / 2 - 1 / q := by linarith [hqs]
      have hinv : 2 / s = 3 - 2 / q := by
        rw [show (2 : ℝ) / s = 2 * (1 / s) by rw [mul_one_div], hinv',
          show (2 : ℝ) / q = 2 * (1 / q) by rw [mul_one_div]]
        ring
      calc
        _ = 2 + (d : ℝ) * (2 / s - 2) := by field_simp [ne_of_gt hs0]; ring
        _ = _ := by rw [hinv]; ring
    have hk : (∫⁻ x, truncatedRieszKernel d R x ^ s ∂volume) ^ (2 / s) =
        K ^ (2 / s) * ENNReal.ofReal (R ^ (2 + (d : ℝ) - 2 * (d : ℝ) / q)) := by
      rw [lintegral_truncatedRieszKernel_rpow_scale hd hR hs0 hsub,
        ENNReal.mul_rpow_of_nonneg _ _ hs2s,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le _) hs2s,
        ← Real.rpow_mul hR.le, hexp]
    have h := lintegral_convolution_sq_le hG (measurable_truncatedRieszKernel d R)
      hq1 hq2 hs1 hs2 hqs
    rw [hk] at h
    change _ ≤ K ^ (2 / s) *
      ENNReal.ofReal (R ^ (2 + (d : ℝ) - 2 * (d : ℝ) / q)) *
      (∫⁻ y, G y ^ q ∂volume) ^ (2 / q)
    calc
      _ ≤ _ := h
      _ = _ := by ac_rfl

/-- The truncated Riesz potential maps a subcritical Lebesgue space to `L²`, with
explicit radius scaling and a finite dimensional constant. -/
theorem lintegral_truncatedRieszPotential_sq_le {d : ℕ} (hd : 0 < d) :
    let q : ℝ := 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (R : ℝ), 0 < R → ∀ G : Point d → ℝ≥0∞,
      Measurable G →
      (∫⁻ x, (∫⁻ y, G y * truncatedRieszKernel d R (x - y) ∂volume) ^ 2 ∂volume) ≤
        C * ENNReal.ofReal (R ^ (2 + (d : ℝ) - 2 * (d : ℝ) / q)) *
          (∫⁻ y, G y ^ q ∂volume) ^ (2 / q) := by
  dsimp only
  let q : ℝ := 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)
  let s : ℝ := 2 * ((d : ℝ) + 1) / (2 * (d : ℝ) + 1)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < (d : ℝ) + 2 := by linarith
  have hb : 0 < 2 * (d : ℝ) + 1 := by linarith
  have hc : 0 < 2 * ((d : ℝ) + 1) := by linarith
  have hq1 : 1 < q := by dsimp [q]; rw [lt_div_iff₀ ha]; nlinarith
  have hq2 : q < 2 := by dsimp [q]; rw [div_lt_iff₀ ha]; nlinarith
  have hs1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ hb]; nlinarith
  have hs2 : s < 2 := by dsimp [s]; rw [div_lt_iff₀ hb]; nlinarith
  have hqs : 1 / q + 1 / s = 3 / 2 := by
    dsimp [q, s]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
    ring
  have hsub : ((d : ℝ) - 1) * s < d := by
    dsimp [s]
    rw [← mul_div_assoc, div_lt_iff₀ hb]
    nlinarith
  exact lintegral_truncatedRieszPotential_sq_le_of_exponents hd hq1 hq2 hs1 hs2 hqs hsub

/-- The Gehring exponent yields a linear radius factor. -/
theorem lintegral_truncatedRieszPotential_sq_le_gehring {d : ℕ} (hd : 2 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (R : ℝ), 0 < R → ∀ G : Point d → ℝ≥0∞,
      Measurable G →
      (∫⁻ x, (∫⁻ y, G y * truncatedRieszKernel d R (x - y) ∂volume) ^ 2 ∂volume) ≤
        C * ENNReal.ofReal R * (∫⁻ y, G y ^ q ∂volume) ^ (2 / q) := by
  dsimp only
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  let s : ℝ := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < (d : ℝ) + 1 := by linarith
  have hb : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hc : 0 < 2 * (d : ℝ) := by linarith
  have hq1 : 1 < q := by dsimp [q]; rw [lt_div_iff₀ ha]; linarith
  have hq2 : q < 2 := by dsimp [q]; rw [div_lt_iff₀ ha]; linarith
  have hs1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ hb]; linarith
  have hs2 : s < 2 := by dsimp [s]; rw [div_lt_iff₀ hb]; linarith
  have hqs : 1 / q + 1 / s = 3 / 2 := by
    dsimp [q, s]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
    ring
  have hsub : ((d : ℝ) - 1) * s < d := by
    dsimp [s]
    rw [← mul_div_assoc, div_lt_iff₀ hb]
    nlinarith
  have hexp : 2 + (d : ℝ) - 2 * (d : ℝ) / q = 1 := by
    dsimp [q]
    field_simp [ne_of_gt ha, ne_of_gt hc]
    ring
  obtain ⟨C, hC, hbound⟩ :=
    lintegral_truncatedRieszPotential_sq_le_of_exponents (by omega) hq1 hq2 hs1 hs2 hqs hsub
  refine ⟨C, hC, ?_⟩
  intro R hR G hG
  simpa only [hexp, Real.rpow_one] using hbound R hR G hG

end
end PercolationClusterHomogenization.Continuum
