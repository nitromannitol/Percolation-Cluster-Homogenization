import PercolationClusterHomogenization.Proofs.Continuum.AppendixASmoothPoincare
import PercolationClusterHomogenization.Proofs.Continuum.AppendixASmoothApproximationSequence
import PercolationClusterHomogenization.Proofs.Continuum.AppendixABlockLimit
import PercolationClusterHomogenization.Proofs.Continuum.AppendixAEnergyLimit
import PercolationClusterHomogenization.Proofs.Continuum.AppendixACenteredLimit

/-!
# Continuum multiscale Poincaré inequality

Smooth approximation extends the continuum estimate to weak Sobolev functions.
-/

open MeasureTheory Set Filter LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.Multiscale
open scoped ENNReal BigOperators Topology

namespace PercolationClusterHomogenization.Continuum

/-- The continuum multiscale Poincaré inequality for weak Sobolev functions. -/
theorem exists_appendixA_weak_multiscalePoincare (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, n < m → ∀ u : WeakW1 (appendixACube d m) 2,
      IntegrableOn u.value (appendixACube d m) ∧
      IntegrableOn (fun x => (u.value x - appendixAAverage m (appendixACube d m) u.value) ^ 2)
        (appendixACube d m) ∧
      IntegrableOn (fun x => ∑ i : Fin d, (u.grad i x) ^ 2) (appendixACube d m) ∧
      (∀ k, k ≤ m → ∀ j ∈ cube (m - k) (0 : Vertex d), ∀ i,
        IntegrableOn (u.grad i) (appendixAPhysicalSubcube d k j)) ∧
      Real.sqrt (appendixAAverage m (appendixACube d m)
        (fun x => (u.value x - appendixAAverage m (appendixACube d m) u.value) ^ 2)) ≤
      C * (3 : ℝ) ^ n * Real.sqrt (appendixAAverage m (appendixACube d m)
        (fun x => ∑ i : Fin d, (u.grad i x) ^ 2)) +
      C * ∑ k ∈ Finset.Ico n m, (3 : ℝ) ^ k * Real.sqrt
        ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ * ∑ j ∈ cube (m - k) (0 : Vertex d),
          ∑ i : Fin d, (appendixAAverage k (appendixAPhysicalSubcube d k j) (u.grad i)) ^ 2) := by
  obtain ⟨C, hC, hsmooth⟩ := exists_appendixA_smooth_multiscalePoincare d
  refine ⟨C, hC, ?_⟩
  intro m n hnm u
  haveI : IsFiniteMeasure (volume.restrict (appendixACube d m)) := ⟨by
    rw [Measure.restrict_apply_univ, volume_appendixACube]
    simp [cubeNormalization]⟩
  have hv : IntegrableOn u.value (appendixACube d m) := u.value_memLp.integrable (by norm_num)
  have hc : MemLp (fun x => u.value x - appendixAAverage m (appendixACube d m) u.value) 2
      (volume.restrict (appendixACube d m)) := u.value_memLp.sub (memLp_const _)
  refine ⟨hv, hc.integrable_sq, integrable_finsetSum _ (fun i _ => (u.grad_memLp i).integrable_sq),
    fun k hk j hj i => u.integrableOn_grad_appendixAPhysicalSubcube hk hj i, ?_⟩
  obtain ⟨f, hf, hval, hgrad⟩ := u.exists_smooth_sequence_appendixACube
  have hfLp (r : ℕ) : MemLp (f r) 2 (volume.restrict (appendixACube d m)) := by
    apply (memLp_two_iff_integrable_sq (hf r).continuous.aestronglyMeasurable.restrict).2
    exact integrableOn_appendixACube_of_continuous d m _ ((hf r).continuous.pow 2)
  have hgLp (r : ℕ) (i : Fin d) : MemLp (partialDeriv i (f r)) 2
      (volume.restrict (appendixACube d m)) := by
    have hd : Continuous (partialDeriv i (f r)) :=
      (((hf r).fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    exact (memLp_two_iff_integrable_sq hd.aestronglyMeasurable.restrict).2
      (integrableOn_appendixACube_of_continuous d m _ (hd.pow 2))
  have hl := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_appendixACube_centered_oscillation u.value f u.value_memLp hfLp hval)
  have he := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_appendixACube_gradient_energy u.grad (fun r i => partialDeriv i (f r))
      u.grad_memLp hgLp hgrad)
  have hb : ∀ k ∈ Finset.Ico n m, Tendsto (fun r : ℕ => (3 : ℝ) ^ k * Real.sqrt
      ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ * ∑ j ∈ cube (m - k) (0 : Vertex d),
        ∑ i : Fin d, (appendixAAverage k (appendixAPhysicalSubcube d k j)
          (partialDeriv i (f r))) ^ 2)) atTop
      (𝓝 ((3 : ℝ) ^ k * Real.sqrt
        ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ * ∑ j ∈ cube (m - k) (0 : Vertex d),
          ∑ i : Fin d, (appendixAAverage k (appendixAPhysicalSubcube d k j) (u.grad i)) ^ 2))) := by
    intro k hk
    exact ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_appendixAPhysicalSubcube_gradient_mean_sq
        (le_of_lt (Finset.mem_Ico.mp hk).2) u.grad (fun r i => partialDeriv i (f r))
        u.grad_memLp hgLp hgrad)).const_mul _
  have hr := (he.const_mul (C * (3 : ℝ) ^ n)).add
    ((tendsto_finsetSum (Finset.Ico n m) hb).const_mul C)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards with r
  exact (hsmooth m n hnm (f r) (hf r)).2.2.2.2

end PercolationClusterHomogenization.Continuum
