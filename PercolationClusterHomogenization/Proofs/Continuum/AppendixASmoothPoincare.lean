import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeRiemannLimit
import PercolationClusterHomogenization.Proofs.Continuum.AppendixASampledEnergy
import PercolationClusterHomogenization.Proofs.Continuum.AppendixASubcubeGradientLimit
import PercolationClusterHomogenization.Proofs.Multiscale.Poincare

/-!
# Smooth continuum multiscale Poincaré inequality

Centered lattice approximations yield the continuum estimate for smooth functions.
-/

open MeasureTheory Set Filter LatticeProb.Percolation Rigidity.Percolation
  Rigidity.Proofs.Multiscale
open scoped BigOperators Topology

namespace PercolationClusterHomogenization.Continuum

noncomputable section

private theorem finset_centered_variance {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (u : α → ℝ) (c : ℝ) :
    (s.card : ℝ)⁻¹ * ∑ x ∈ s, (u x - ((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y)) ^ 2 =
      (s.card : ℝ)⁻¹ * ∑ x ∈ s, (u x - c) ^ 2 -
        (((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y) - c) ^ 2 := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have heq : ∀ x, (u x - ((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y)) ^ 2 =
      (u x - c) ^ 2 - 2 * (((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y) - c) * (u x - c) +
        (((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y) - c) ^ 2 := by
    intro x
    ring
  have hsum : (∑ x ∈ s, (u x - c)) = (∑ x ∈ s, u x) - (s.card : ℝ) * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum2 : (∑ x ∈ s, (u x - ((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y)) ^ 2) =
      (∑ x ∈ s, (u x - c) ^ 2) -
      2 * (((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y) - c) * (∑ x ∈ s, (u x - c)) +
      (s.card : ℝ) * (((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y) - c) ^ 2 := by
    calc
      _ = ∑ x ∈ s, ((u x - c) ^ 2 -
          2 * (((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y) - c) * (u x - c) +
          (((s.card : ℝ)⁻¹ * ∑ y ∈ s, u y) - c) ^ 2) :=
        Finset.sum_congr rfl (fun x _ => heq x)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
  rw [hsum2, hsum]
  field_simp
  ring

/-- The discrete centered oscillation converges to the physical centered oscillation. -/
theorem tendsto_appendixALattice_centered_oscillation (d m : ℕ)
    (f : Point d → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ =>
      ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ z ∈ cube (m + N) 0,
          (f (fun i => ((3 : ℝ) ^ N)⁻¹ * (z i : ℝ)) -
            finsetMean (cube (m + N) 0)
              (fun w => f (fun i => ((3 : ℝ) ^ N)⁻¹ * (w i : ℝ)))) ^ 2) atTop
      (𝓝 (appendixAAverage m (appendixACube d m)
        (fun x => (f x - appendixAAverage m (appendixACube d m) f) ^ 2))) := by
  let c := appendixAAverage m (appendixACube d m) f
  have hmean := tendsto_appendixALattice_mean d m f hf.continuousOn
  have hsq := tendsto_appendixALattice_mean d m (fun x => (f x - c) ^ 2)
    ((hf.sub continuous_const).pow 2).continuousOn
  have ht := hsq.sub ((hmean.sub (tendsto_const_nhds (x := c))).pow 2)
  dsimp [c] at ht
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] at ht
  convert ht using 1
  funext N
  simpa only [finsetMean, cube, originCube] using
    (finset_centered_variance (cube (m + N) (0 : Vertex d))
      (Finset.card_pos.mp (card_cube_pos (m + N) (0 : Vertex d)))
      (fun w => f (fun i => ((3 : ℝ) ^ N)⁻¹ * (w i : ℝ)))
      (appendixAAverage m (appendixACube d m) f))

private theorem pow_scale_sqrt (k N : ℕ) (E : ℝ) :
    (3 : ℝ) ^ (k + N) * Real.sqrt E =
      3 ^ k * Real.sqrt ((((3 : ℝ) ^ N)⁻¹)⁻¹ ^ 2 * E) := by
  rw [inv_inv, Real.sqrt_mul (sq_nonneg _) E, Real.sqrt_sq (by positivity), pow_add]
  ring

/-- Continuous functions are integrable on a physical cube. -/
theorem integrableOn_appendixACube_of_continuous (d m : ℕ) (f : Point d → ℝ)
    (hf : Continuous f) : IntegrableOn f (appendixACube d m) := by
  have hsub : appendixACube d m ⊆ Metric.closedBall (0 : Point d) ((3 : ℝ) ^ m / 2) := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    simpa only [Real.norm_eq_abs] using (le_of_lt (hx i))
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub

/-- The continuum multiscale Poincaré inequality for globally smooth functions. -/
theorem exists_appendixA_smooth_multiscalePoincare (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, n < m → ∀ f : Point d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f →
      IntegrableOn f (appendixACube d m) ∧
      IntegrableOn (fun x => (f x - appendixAAverage m (appendixACube d m) f) ^ 2)
        (appendixACube d m) ∧
      IntegrableOn (fun x => ∑ i : Fin d, (partialDeriv i f x) ^ 2) (appendixACube d m) ∧
      (∀ k j i, IntegrableOn (partialDeriv i f) (appendixAPhysicalSubcube d k j)) ∧
      Real.sqrt (appendixAAverage m (appendixACube d m)
        (fun x => (f x - appendixAAverage m (appendixACube d m) f) ^ 2)) ≤
      C * (3 : ℝ) ^ n * Real.sqrt (appendixAAverage m (appendixACube d m)
        (fun x => ∑ i : Fin d, (partialDeriv i f x) ^ 2)) +
      C * ∑ k ∈ Finset.Ico n m, (3 : ℝ) ^ k * Real.sqrt
        ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ * ∑ j ∈ cube (m - k) (0 : Vertex d),
          ∑ i : Fin d, (appendixAAverage k (appendixAPhysicalSubcube d k j)
            (partialDeriv i f)) ^ 2) := by
  obtain ⟨C, hC, hdiscrete⟩ := multiscalePoincare_holds d
  refine ⟨C, hC, ?_⟩
  intro m n hnm f hf
  refine ⟨integrableOn_appendixACube_of_continuous d m f hf.continuous,
    integrableOn_appendixACube_of_continuous d m _
      ((hf.continuous.sub continuous_const).pow 2), ?_, ?_, ?_⟩
  · apply integrableOn_appendixACube_of_continuous
    exact continuous_finsetSum _ (fun i _ =>
      (((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous).pow 2)
  · intro k j i
    exact integrableOn_partialDeriv_physicalSubcube d k j i f hf
  let u : ℕ → Vertex d → ℝ := fun N w =>
    f (fun i => ((3 : ℝ) ^ N)⁻¹ * (w i : ℝ))
  let E : ℕ → ℝ := fun N => ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
    ∑ z ∈ cube (m + N) 0, gradNormSq (cube (m + N) 0) (u N) z
  let B : ℕ → ℕ → ℝ := fun N k =>
    subcubeGradMeanSq (m + N) (0 : Vertex d) (k + N) (u N)
  have hleft := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_appendixALattice_centered_oscillation d m f hf.continuous)
  have henergy := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_appendixALattice_sampled_gradient_integral d m f hf)
  have hblocks : ∀ k ∈ Finset.Ico n m, Tendsto (fun N : ℕ =>
      (3 : ℝ) ^ k * Real.sqrt ((((3 : ℝ) ^ N)⁻¹)⁻¹ ^ 2 * B N k)) atTop
      (𝓝 ((3 : ℝ) ^ k * Real.sqrt
        ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ * ∑ j ∈ cube (m - k) (0 : Vertex d),
          ∑ i : Fin d, (appendixAAverage k (appendixAPhysicalSubcube d k j)
            (partialDeriv i f)) ^ 2))) := by
    intro k hk
    exact ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_appendixALattice_subcube_gradient_mean_sq_integral d k m
        (le_of_lt (Finset.mem_Ico.mp hk).2) f hf)).const_mul _
  have hright := (henergy.const_mul (C * (3 : ℝ) ^ n)).add
    ((tendsto_finsetSum (Finset.Ico n m) hblocks).const_mul C)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [eventually_ge_atTop m] with N hN
  have hN' : (m : ℝ) ≤ N := by exact_mod_cast hN
  have hhalf : ((m + N : ℕ) : ℝ) / 2 ≤ (n + N : ℕ) := by
    push_cast
    linarith [show (0 : ℝ) ≤ n by positivity]
  have hd := hdiscrete (m + N) (n + N) hhalf (Nat.add_le_add_right hnm.le N) 0 (u N)
  change _ ≤ C * (3 : ℝ) ^ (n + N) * Real.sqrt (E N) +
    C * ∑ k ∈ Finset.Ico (n + N) (m + N),
      (3 : ℝ) ^ k * Real.sqrt (subcubeGradMeanSq (m + N) 0 k (u N)) at hd
  rw [← Finset.sum_Ico_add' _ n m N] at hd
  rw [mul_assoc C ((3 : ℝ) ^ (n + N)) (Real.sqrt (E N)), pow_scale_sqrt] at hd
  simp_rw [pow_scale_sqrt] at hd
  simpa only [B, E, u, Function.comp_apply, mul_assoc] using hd

end
end PercolationClusterHomogenization.Continuum
