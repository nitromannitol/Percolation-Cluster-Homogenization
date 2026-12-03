import PercolationClusterHomogenization.Proofs.Continuum.YoungConvolution
import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev
import Mathlib.Analysis.LConvolution

/-!
# Young's convolution inequality

The positive Young convolution inequality with subcritical exponents.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- The positive convolution maps `L^q × L^s` into `L²` at the Young exponents. -/
theorem lintegral_convolution_sq_le {d : ℕ} {f k : Point d → ℝ≥0∞}
    (hf : Measurable f) (hk : Measurable k)
    {q s : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hqs : 1 / q + 1 / s = 3 / 2) :
    (∫⁻ x, (∫⁻ y, f y * k (x - y) ∂volume) ^ 2 ∂volume) ≤
      (∫⁻ y, f y ^ q ∂volume) ^ (2 / q) *
        (∫⁻ y, k y ^ s ∂volume) ^ (2 / s) := by
  let F : ℝ≥0∞ := ∫⁻ y, f y ^ q ∂volume
  let K : ℝ≥0∞ := ∫⁻ y, k y ^ s ∂volume
  let A : Point d → ℝ≥0∞ := fun x => ∫⁻ y, f y ^ q * k (x - y) ^ s ∂volume
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have ha : 0 ≤ 2 / q - 1 := by rw [sub_nonneg, le_div_iff₀ hq0]; linarith
  have hb : 0 ≤ 2 / s - 1 := by rw [sub_nonneg, le_div_iff₀ hs0]; linarith
  have hm : Measurable A := by
    dsimp [A]
    exact Measurable.lintegral_prod_right (by fun_prop)
  have hkinv (x : Point d) : (∫⁻ y, k (x - y) ^ s ∂volume) = K := by
    exact lintegral_sub_left_eq_self (fun y => k y ^ s) x
  have hpoint (x : Point d) : (∫⁻ y, f y * k (x - y) ∂volume) ^ 2 ≤
      A x * F ^ (2 / q - 1) * K ^ (2 / s - 1) := by
    have h := lintegral_mul_sq_le (μ := volume) (g := fun y => k (x - y))
      hf.aemeasurable ((hk.comp (measurable_const.sub measurable_id)).aemeasurable)
      hq1 hq2 hs1 hs2 hqs
    simpa only [F, K, A, hkinv] using h
  have hA : (∫⁻ x, A x ∂volume) = F * K := by
    dsimp [A, F, K]
    rw [lintegral_lintegral_swap (by fun_prop)]
    calc
      _ = ∫⁻ y, f y ^ q * (∫⁻ x, k (x - y) ^ s ∂volume) ∂volume := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ (by fun_prop)]
      _ = _ := by
        have htrans (y : Point d) : (∫⁻ x, k (x - y) ^ s ∂volume) =
            ∫⁻ x, k x ^ s ∂volume :=
          lintegral_sub_right_eq_self (fun x => k x ^ s) y
        simp_rw [htrans]
        rw [lintegral_mul_const _ (hf.pow_const q)]
  calc
    _ ≤ ∫⁻ x, A x * F ^ (2 / q - 1) * K ^ (2 / s - 1) ∂volume := lintegral_mono hpoint
    _ = (F * K) * F ^ (2 / q - 1) * K ^ (2 / s - 1) := by
      rw [lintegral_mul_const _ (hm.mul_const _), lintegral_mul_const _ hm, hA]
    _ = _ := by
      change (F * K) * F ^ (2 / q - 1) * K ^ (2 / s - 1) =
        F ^ (2 / q) * K ^ (2 / s)
      rw [show (F * K) * F ^ (2 / q - 1) * K ^ (2 / s - 1) =
        (F * F ^ (2 / q - 1)) * (K * K ^ (2 / s - 1)) by ac_rfl]
      have hF : F * F ^ (2 / q - 1) = F ^ (2 / q) := by
        calc
          _ = F ^ (1 : ℝ) * F ^ (2 / q - 1) := by rw [ENNReal.rpow_one]
          _ = F ^ (1 + (2 / q - 1)) :=
            (ENNReal.rpow_add_of_nonneg _ _ (by norm_num) ha).symm
          _ = _ := by congr 1; ring
      have hK : K * K ^ (2 / s - 1) = K ^ (2 / s) := by
        calc
          _ = K ^ (1 : ℝ) * K ^ (2 / s - 1) := by rw [ENNReal.rpow_one]
          _ = K ^ (1 + (2 / s - 1)) :=
            (ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hb).symm
          _ = _ := by congr 1; ring
      rw [hF, hK]

end PercolationClusterHomogenization.Continuum
