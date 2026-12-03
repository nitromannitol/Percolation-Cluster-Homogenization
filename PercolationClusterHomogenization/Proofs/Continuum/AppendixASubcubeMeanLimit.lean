import PercolationClusterHomogenization.Proofs.Continuum.AppendixASubcubeContainment

/-!
# Convergence of means on physical subcubes

Strong convergence on the parent cube gives convergence of the normalized subcube means.
-/

open MeasureTheory Set Filter LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.Multiscale
open scoped ENNReal Topology

namespace PercolationClusterHomogenization.Continuum

/-- Strong square-mean convergence on the parent cube implies convergence of each contained
physical subcube average. -/
theorem tendsto_appendixAPhysicalSubcube_average {d k m : ℕ} (hkm : k ≤ m)
    {j : Vertex d} (hj : j ∈ cube (m - k) (0 : Vertex d))
    (f : Point d → ℝ) (F : ℕ → Point d → ℝ)
    (hf : MemLp f 2 (volume.restrict (appendixACube d m)))
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict (appendixACube d m)))
    (hconv : Tendsto (fun n => eLpNorm (F n - f) 2 (volume.restrict (appendixACube d m)))
      atTop (𝓝 0)) :
    Tendsto (fun n => appendixAAverage k (appendixAPhysicalSubcube d k j) (F n)) atTop
      (𝓝 (appendixAAverage k (appendixAPhysicalSubcube d k j) f)) := by
  let V := appendixAPhysicalSubcube d k j
  have hsub : V ⊆ appendixACube d m := appendixAPhysicalSubcube_subset_appendixACube hkm hj
  have hμ : volume.restrict V ≤ volume.restrict (appendixACube d m) :=
    Measure.restrict_mono hsub le_rfl
  haveI : IsFiniteMeasure (volume.restrict V) := ⟨by
    apply lt_of_le_of_lt (hμ Set.univ)
    rw [Measure.restrict_apply_univ, volume_appendixACube]
    simp [cubeNormalization]⟩
  have hfV := hf.mono_measure hμ
  have hFV (n : ℕ) := (hF n).mono_measure hμ
  have hconvV : Tendsto (fun n => eLpNorm (F n - f) 2 (volume.restrict V)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    · intro n; exact bot_le
    · intro n; exact eLpNorm_mono_measure _ hμ
  have hfinite : (volume.restrict V) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal -
      1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h1 : Tendsto (fun n => eLpNorm (F n - f) 1 (volume.restrict V)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hconvV (Or.inr hfinite))
    · intro n; exact bot_le
    · intro n
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, one_div, inv_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
          ((hFV n).aestronglyMeasurable.sub hfV.aestronglyMeasurable)
  have hi := tendsto_integral_of_L1' f hfV.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n => (hFV n).integrable (by norm_num)) h1
  simpa only [appendixAAverage, smul_eq_mul] using hi.const_mul (((3 : ℝ) ^ k) ^ d)⁻¹

end PercolationClusterHomogenization.Continuum
