import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeGradientLimit

/-!
# Sampled discrete gradient energy

The normalized energy of smooth physical samples converges to continuum gradient energy.
-/

open MeasureTheory Set Filter LatticeProb.Percolation Rigidity.Percolation
  Rigidity.Proofs.Multiscale
open scoped BigOperators Topology

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- Smooth physical samples have the continuum gradient-energy limit. -/
theorem tendsto_appendixALattice_sampled_gradient_energy (d m : ℕ)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (fun N : ℕ =>
      (((3 : ℝ) ^ N)⁻¹)⁻¹ ^ 2 *
        (((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
          ∑ z ∈ cube (m + N) 0,
            gradNormSq (cube (m + N) 0)
              (fun w => f (fun j => ((3 : ℝ) ^ N)⁻¹ * (w j : ℝ))) z)) atTop
      (𝓝 (∑ i : Fin d, appendixAAverage m (appendixACube d m)
        (fun x => (partialDeriv i f x) ^ 2))) := by
  have ht := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_appendixALattice_coordinate_energy d m i f hf)
  convert ht using 1
  funext N
  rw [cube_mean_gradNormSq_eq]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hzi : z + unitVec i ∈ cube (m + N) (0 : Vertex d)
  · simp only [hzi, if_pos]
    have hc : (fun j => ((3 : ℝ) ^ N)⁻¹ * ((z + unitVec i) j : ℝ)) =
        (fun j => ((3 : ℝ) ^ N)⁻¹ * (z j : ℝ)) +
          ((3 : ℝ) ^ N)⁻¹ • Pi.single i 1 := by
      funext j
      simp [unitVec, Pi.single_apply, mul_add]
    rw [hc]
    simp only [div_eq_mul_inv]
    ring
  · simp [hzi]


/-- The finite sum of coordinate averages is the average squared gradient magnitude. -/
theorem sum_appendixAAverage_partialDeriv_sq (d m : ℕ) (f : Point d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∑ i : Fin d, appendixAAverage m (appendixACube d m)
        (fun x => (partialDeriv i f x) ^ 2)) =
      appendixAAverage m (appendixACube d m)
        (fun x => ∑ i : Fin d, (partialDeriv i f x) ^ 2) := by
  have hsub : appendixACube d m ⊆ Metric.closedBall (0 : Point d) ((3 : ℝ) ^ m / 2) := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    simpa only [Real.norm_eq_abs] using (le_of_lt (hx i))
  have hi (i : Fin d) : IntegrableOn (fun x => (partialDeriv i f x) ^ 2)
      (appendixACube d m) := by
    have hd : Continuous (partialDeriv i f) :=
      ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    exact ((hd.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub
  simp only [appendixAAverage, smul_eq_mul, ← Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]

/-- The scaled discrete gradient energies converge to the normalized integral of the
squared Euclidean gradient. -/
theorem tendsto_appendixALattice_sampled_gradient_integral (d m : ℕ)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (fun N : ℕ =>
      (((3 : ℝ) ^ N)⁻¹)⁻¹ ^ 2 *
        (((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
          ∑ z ∈ cube (m + N) 0,
            gradNormSq (cube (m + N) 0)
              (fun w => f (fun j => ((3 : ℝ) ^ N)⁻¹ * (w j : ℝ))) z)) atTop
      (𝓝 (appendixAAverage m (appendixACube d m)
        (fun x => ∑ i : Fin d, (partialDeriv i f x) ^ 2))) := by
  rw [← sum_appendixAAverage_partialDeriv_sq d m f hf]
  exact tendsto_appendixALattice_sampled_gradient_energy d m f hf

end
end PercolationClusterHomogenization.Continuum
