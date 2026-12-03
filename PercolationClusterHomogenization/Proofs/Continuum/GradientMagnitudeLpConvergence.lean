import PercolationClusterHomogenization.Proofs.Continuum.GradientNorm

/-!
# Strong convergence of gradient magnitudes

Coordinatewise strong convergence implies strong convergence of Euclidean magnitudes.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- The difference of Euclidean magnitudes is bounded by the sum of coordinate differences. -/
theorem abs_gradMagnitude_sub_le_sum {d : ℕ} (g h : Fin d → Point d → ℝ) (x : Point d) :
    |gradMagnitude g x - gradMagnitude h x| ≤ ∑ i, |g i x - h i x| := by
  have hv : vectorAt g x - vectorAt h x = vectorAt (g - h) x := by
    rw [WithLp.ext_iff]
    rfl
  calc
    |gradMagnitude g x - gradMagnitude h x| = |‖vectorAt g x‖ - ‖vectorAt h x‖| := by
      rw [gradMagnitude_eq_norm, gradMagnitude_eq_norm]
    _ ≤ ‖vectorAt g x - vectorAt h x‖ := abs_norm_sub_norm_le _ _
    _ = Real.sqrt (∑ i, (g i x - h i x) ^ 2) := by
      rw [hv, ← gradMagnitude_eq_norm]
      rfl
    _ ≤ ∑ i, |g i x - h i x| := by
      apply (Real.sqrt_le_iff).2
      constructor
      · exact Finset.sum_nonneg fun i _ => abs_nonneg _
      · simpa only [sq_abs] using
          (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun i : Fin d => |g i x - h i x|) (fun i _ => abs_nonneg _))

/-- Strong coordinatewise convergence implies strong convergence of gradient magnitudes. -/
theorem tendsto_eLpNorm_gradMagnitude_sub {d : ℕ} {μ : Measure (Point d)} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (g : Fin d → Point d → ℝ) (G : ℕ → Fin d → Point d → ℝ)
    (hg : ∀ i, MemLp (g i) q μ) (hG : ∀ n i, MemLp (G n i) q μ)
    (hconv : ∀ i, Tendsto (fun n => eLpNorm (G n i - g i) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (gradMagnitude (G n) - gradMagnitude g) q μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ i, eLpNorm (G n i - g i) q μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := fun i n => eLpNorm (G n i - g i) q μ)
        (a := fun _ => (0 : ℝ≥0∞)) Finset.univ (fun i _ => hconv i))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
  · intro n
    exact bot_le
  · intro n
    calc
      eLpNorm (gradMagnitude (G n) - gradMagnitude g) q μ ≤
          eLpNorm (∑ i, fun x => |G n i x - g i x|) q μ := by
        apply eLpNorm_mono_real
        intro x
        simpa only [Pi.sub_apply, Finset.sum_apply, Real.norm_eq_abs] using
          abs_gradMagnitude_sub_le_sum (G n) g x
      _ ≤ ∑ i, eLpNorm (fun x => |G n i x - g i x|) q μ := by
        apply eLpNorm_sum_le _ hq
        intro i _
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          ((hG n i).aestronglyMeasurable.sub (hg i).aestronglyMeasurable).norm
      _ = ∑ i, eLpNorm (G n i - g i) q μ := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using eLpNorm_norm (G n i - g i)

end
end PercolationClusterHomogenization.Continuum
