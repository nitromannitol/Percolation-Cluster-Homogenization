import PercolationClusterHomogenization.Proofs.Continuum.AppendixAParentMeanLimit
import PercolationClusterHomogenization.Proofs.Continuum.AppendixASquareMeanLimit

/-!
# Convergence of centered oscillation

The centered square mean is continuous under strong convergence on a physical cube.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PercolationClusterHomogenization.Continuum

/-- The physical centered square mean is continuous under strong square-mean convergence. -/
theorem tendsto_appendixACube_centered_oscillation {d m : ℕ} (f : Point d → ℝ)
    (F : ℕ → Point d → ℝ)
    (hf : MemLp f 2 (volume.restrict (appendixACube d m)))
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict (appendixACube d m)))
    (hconv : Tendsto (fun n => eLpNorm (F n - f) 2 (volume.restrict (appendixACube d m)))
      atTop (𝓝 0)) :
    Tendsto (fun n => appendixAAverage m (appendixACube d m)
      (fun x => (F n x - appendixAAverage m (appendixACube d m) (F n)) ^ 2)) atTop
      (𝓝 (appendixAAverage m (appendixACube d m)
        (fun x => (f x - appendixAAverage m (appendixACube d m) f) ^ 2))) := by
  let μ := volume.restrict (appendixACube d m)
  haveI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, volume_appendixACube]
    simp [cubeNormalization]⟩
  let c : ℝ := appendixAAverage m (appendixACube d m) f
  let C : ℕ → ℝ := fun n => appendixAAverage m (appendixACube d m) (F n)
  have hc : Tendsto (fun n => C n - c) atTop (𝓝 0) := by
    simpa only [C, c, sub_self] using (tendsto_appendixACube_average f F hf hF hconv).sub
      (tendsto_const_nhds (x := c))
  have hp : μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hc2 : Tendsto (fun n => eLpNorm (fun _ : Point d => C n - c) 2 μ) atTop (𝓝 0) := by
    have he := (continuous_enorm.tendsto (0 : ℝ)).comp hc
    have ht := ENNReal.Tendsto.mul_const he (Or.inr hp)
    simpa only [eLpNorm_const' _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞), enorm_zero, zero_mul, Function.comp_def] using ht
  let f' : Point d → ℝ := fun x => f x - c
  let F' : ℕ → Point d → ℝ := fun n x => F n x - C n
  have hf' : MemLp f' 2 μ := hf.sub (memLp_const c)
  have hF' (n : ℕ) : MemLp (F' n) 2 μ := (hF n).sub (memLp_const (C n))
  have hconv' : Tendsto (fun n => eLpNorm (F' n - f') 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hconv.add hc2)
    · intro n; exact bot_le
    · intro n
      have heq : F' n - f' = (F n - f) - (fun _ : Point d => C n - c) := by
        ext x
        simp only [F', f', Pi.sub_apply]
        ring
      change eLpNorm (F' n - f') 2 μ ≤
        eLpNorm (F n - f) 2 μ + eLpNorm (fun _ : Point d => C n - c) 2 μ
      rw [heq]
      exact eLpNorm_sub_le ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable)
        aestronglyMeasurable_const (by norm_num)
  have ht := (tendsto_integral_sq_appendixACube f' F' hf' hF' hconv').const_mul
    ((((3 : ℝ) ^ m) ^ d)⁻¹)
  simpa only [appendixAAverage, smul_eq_mul, f', F', c, C] using ht

end PercolationClusterHomogenization.Continuum
