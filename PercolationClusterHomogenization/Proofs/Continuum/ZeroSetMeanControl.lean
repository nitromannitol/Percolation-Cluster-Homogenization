import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure

/-!
# Control by oscillation on a set with a zero portion

A positive-measure zero set controls the constant in an L² oscillation estimate.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A function vanishing on a positive fraction of a finite-measure set is controlled
by its oscillation about any constant. -/
theorem integral_sq_le_of_ae_eq_zero_on {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {B E : Set α} (hBt : μ B ≠ ⊤) (hEB : E ⊆ B)
    {θ : ℝ} (hθ : 0 < θ) (hE : θ * μ.real B ≤ μ.real E)
    {f : α → ℝ} (hf : MemLp f 2 (μ.restrict B))
    (hf0 : ∀ᵐ x ∂μ.restrict E, f x = 0) (m : ℝ) :
    (∫ x in B, f x ^ 2 ∂μ) ≤
      2 * (1 + θ⁻¹) * ∫ x in B, (f x - m) ^ 2 ∂μ := by
  letI : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hBt
  have hm : MemLp (fun x => f x - m) 2 (μ.restrict B) := hf.sub (memLp_const m)
  have hfint : IntegrableOn (fun x => f x ^ 2) B μ := hf.integrable_sq
  have hmint : IntegrableOn (fun x => (f x - m) ^ 2) B μ := hm.integrable_sq
  have hconst : IntegrableOn (fun _ : α => m ^ 2) B μ := integrable_const _
  have hEeq : ∫ x in E, (f x - m) ^ 2 ∂μ = μ.real E * m ^ 2 := by
    calc
      _ = ∫ _x in E, m ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf0] with x hx
        simp only [hx, zero_sub, neg_sq]
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have hEbound : μ.real E * m ^ 2 ≤ ∫ x in B, (f x - m) ^ 2 ∂μ := by
    rw [← hEeq]
    exact setIntegral_mono_set hmint (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall hEB)
  have hbound : θ * μ.real B * m ^ 2 ≤ ∫ x in B, (f x - m) ^ 2 ∂μ := by
    exact (mul_le_mul_of_nonneg_right hE (sq_nonneg m)).trans hEbound
  have hsum : ∫ x in B, f x ^ 2 ∂μ ≤
      2 * (∫ x in B, (f x - m) ^ 2 ∂μ + μ.real B * m ^ 2) := by
    calc
      _ ≤ ∫ x in B, 2 * ((f x - m) ^ 2 + m ^ 2) ∂μ := by
        apply integral_mono_ae hfint ((hmint.add hconst).const_mul 2)
        exact Filter.Eventually.of_forall fun x => by
          change f x ^ 2 ≤ 2 * ((f x - m) ^ 2 + m ^ 2)
          nlinarith [sq_nonneg (f x - 2 * m)]
      _ = _ := by rw [integral_const_mul, integral_add hmint hconst, setIntegral_const, smul_eq_mul]
  have hi : 0 ≤ ∫ x in B, (f x - m) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  have hinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hmul : θ⁻¹ * (θ * μ.real B * m ^ 2) ≤
      θ⁻¹ * ∫ x in B, (f x - m) ^ 2 ∂μ := mul_le_mul_of_nonneg_left hbound hinv.le
  have hc : μ.real B * m ^ 2 ≤ θ⁻¹ * ∫ x in B, (f x - m) ^ 2 ∂μ := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul] using hmul
  nlinarith

end
end PercolationClusterHomogenization.Continuum
