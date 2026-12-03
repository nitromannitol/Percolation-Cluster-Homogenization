import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeGradientLimit

/-!
# Limits of subcube gradient averages

The normalized coordinate gradient on a fixed physical subcube converges to its continuum mean.
-/

open MeasureTheory Set Filter LatticeProb.Percolation Rigidity.Percolation
  Rigidity.Proofs.Multiscale
open scoped BigOperators Topology

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- Translation by the center identifies a triadic cube with the centered cube. -/
theorem mem_cube_translate_iff (d k : ℕ) (j x : Vertex d) :
    x + powMulEmb k j ∈ cube k j ↔ x ∈ cube k (0 : Vertex d) := by
  rw [mem_cube_iff, mem_cube_iff]
  simp only [Pi.add_apply, powMulEmb, Function.Embedding.coeFn_mk, Pi.zero_apply, mul_zero,
    sub_zero]
  simp only [add_sub_cancel_right]

/-- Translation of a lattice cube preserves the coordinate gradient sum. -/
theorem gradSum_cube_translate (d k : ℕ) (j : Vertex d) (u : Vertex d → ℝ) (i : Fin d) :
    gradSum (cube k j) u i =
      gradSum (cube k 0) (fun x => u (x + powMulEmb k j)) i := by
  simp only [gradSum]
  symm
  apply Finset.sum_bij (fun x _ => x + powMulEmb k j)
  · intro x hx
    exact (mem_cube_translate_iff d k j x).2 hx
  · intro x hx y hy h
    exact add_right_cancel h
  · intro y hy
    refine ⟨y - powMulEmb k j, ?_, sub_add_cancel _ _⟩
    apply (mem_cube_translate_iff d k j _).1
    simpa only [sub_add_cancel] using hy
  · intro x hx
    have hmem : (x + powMulEmb k j) + unitVec i ∈ cube k j ↔
        x + unitVec i ∈ cube k (0 : Vertex d) := by
      simpa only [add_assoc, add_comm, add_left_comm] using
        (mem_cube_translate_iff d k j (x + unitVec i))
    by_cases h : x + unitVec i ∈ cube k (0 : Vertex d)
    · simp only [h, hmem.mpr h, if_true]
      rw [add_right_comm x (unitVec i) (powMulEmb k j)]
    · simp only [h, (mt hmem.mp h), if_false]

/-- The scaled coordinate gradient mean on a fixed physical subcube tends to the mean
partial derivative of the corresponding translated function. -/
theorem tendsto_appendixALattice_subcube_coordinate_mean (d k : ℕ) (j : Vertex d)
    (i : Fin d) (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (fun N : ℕ => (((3 : ℝ) ^ N)⁻¹)⁻¹ *
      ((((3 : ℝ) ^ (k + N)) ^ d)⁻¹ *
        gradSum (cube (k + N) j)
          (fun w => f (fun a => ((3 : ℝ) ^ N)⁻¹ * (w a : ℝ))) i)) atTop
      (𝓝 (appendixAAverage k (appendixACube d k)
        (partialDeriv i (fun x => f (x + fun a => (3 : ℝ) ^ k * (j a : ℝ)))))) := by
  let t : Point d := fun a => (3 : ℝ) ^ k * (j a : ℝ)
  let g : Point d → ℝ := fun x => f (x + t)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_id.add contDiff_const)
  have hd : Continuous (partialDeriv i g) :=
    ((hg.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  let F : ℕ → Point d → ℝ := fun N x =>
    (g (x + ((3 : ℝ) ^ N)⁻¹ • Pi.single i 1) - g x) / ((3 : ℝ) ^ N)⁻¹
  have ht := tendsto_appendixALattice_edge_mean_of_uniform d k i F (partialDeriv i g) hd
    (tendstoUniformlyOn_triadic_coordinate_difference d k i g hg)
  convert ht using 1
  funext N
  rw [gradSum_cube_translate]
  simp only [gradSum, card_cube, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hx' : x + unitVec i ∈ cube (k + N) (0 : Vertex d)
  · simp only [hx', if_pos]
    have hpoint (w : Vertex d) :
        (fun a => ((3 : ℝ) ^ N)⁻¹ * ((w + powMulEmb (k + N) j) a : ℝ)) =
          (fun a => ((3 : ℝ) ^ N)⁻¹ * (w a : ℝ)) + t := by
      funext a
      simp only [Pi.add_apply, powMulEmb, Function.Embedding.coeFn_mk, Int.cast_add,
        Int.cast_mul, Int.cast_pow, Int.cast_ofNat, t, pow_add]
      have hn : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp
    rw [hpoint, hpoint]
    have hstep : (fun a => ((3 : ℝ) ^ N)⁻¹ * ((x + unitVec i) a : ℝ)) =
        (fun a => ((3 : ℝ) ^ N)⁻¹ * (x a : ℝ)) +
          ((3 : ℝ) ^ N)⁻¹ • Pi.single i 1 := by
      funext a
      simp [unitVec, Pi.single_apply, mul_add]
    rw [hstep]
    simp only [F, g, div_eq_mul_inv]
    ring
  · simp [hx', F]


/-- The scaled mean square of the subcube gradient averages converges to the finite
mean of squared continuum coordinate averages. -/
theorem tendsto_appendixALattice_subcube_gradient_mean_sq (d k m : ℕ) (hkm : k ≤ m)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (fun N : ℕ => (((3 : ℝ) ^ N)⁻¹)⁻¹ ^ 2 *
      subcubeGradMeanSq (m + N) (0 : Vertex d) (k + N)
        (fun w => f (fun a => ((3 : ℝ) ^ N)⁻¹ * (w a : ℝ)))) atTop
      (𝓝 ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ * ∑ j ∈ cube (m - k) (0 : Vertex d),
        ∑ i : Fin d, (appendixAAverage k (appendixACube d k)
          (partialDeriv i (fun x => f (x + fun a => (3 : ℝ) ^ k * (j a : ℝ))))) ^ 2)) := by
  have ht := (tendsto_finsetSum (cube (m - k) (0 : Vertex d)) (fun j _ =>
    tendsto_finsetSum Finset.univ (fun i _ =>
      (tendsto_appendixALattice_subcube_coordinate_mean d k j i f hf).pow 2))).const_mul
        ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹)
  convert ht using 1
  funext N
  rw [subcubeGradMeanSq_eq (Nat.add_le_add_right hkm N)]
  rw [Nat.add_sub_add_right]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring


/-- The physical cube of side `3^k` centered at `3^k j`. -/
def appendixAPhysicalSubcube (d k : ℕ) (j : Vertex d) : Set (Point d) :=
  (fun x : Point d => x + fun a => (3 : ℝ) ^ k * (j a : ℝ)) '' appendixACube d k

/-- Coordinate derivatives commute with translations. -/
theorem partialDeriv_translate (d : ℕ) (i : Fin d) (f : Point d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t x : Point d) :
    partialDeriv i (fun y => f (y + t)) x = partialDeriv i f (x + t) := by
  have ht := ((hf.differentiable (by simp) (x + t)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const t)).fderiv
  simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] at ht
  simp only [partialDeriv, ht]

/-- The translated coordinate derivative is integrable on each physical subcube. -/
theorem integrableOn_partialDeriv_physicalSubcube (d k : ℕ) (j : Vertex d) (i : Fin d)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    IntegrableOn (partialDeriv i f) (appendixAPhysicalSubcube d k j) := by
  let t : Point d := fun a => (3 : ℝ) ^ k * (j a : ℝ)
  have hd : Continuous (partialDeriv i f) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hsub : appendixACube d k ⊆ Metric.closedBall (0 : Point d) ((3 : ℝ) ^ k / 2) := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro a
    simpa only [Real.norm_eq_abs] using (le_of_lt (hx a))
  have hi : IntegrableOn (fun x : Point d => partialDeriv i f (x + t)) (appendixACube d k) :=
    ((hd.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hsub
  exact ((measurePreserving_add_right (volume : Measure (Point d)) t).integrableOn_image
    (MeasurableEquiv.addRight t).measurableEmbedding).2 hi

/-- A translated derivative average equals the average over the physical subcube. -/
theorem appendixAAverage_translate_partialDeriv (d k : ℕ) (j : Vertex d) (i : Fin d)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    appendixAAverage k (appendixACube d k)
        (partialDeriv i (fun x => f (x + fun a => (3 : ℝ) ^ k * (j a : ℝ)))) =
      appendixAAverage k (appendixAPhysicalSubcube d k j) (partialDeriv i f) := by
  let t : Point d := fun a => (3 : ℝ) ^ k * (j a : ℝ)
  have heq : partialDeriv i (fun x => f (x + t)) = fun x => partialDeriv i f (x + t) := by
    funext x
    exact partialDeriv_translate d i f hf t x
  rw [show (fun x => f (x + fun a => (3 : ℝ) ^ k * (j a : ℝ))) =
    (fun x => f (x + t)) by rfl, heq]
  unfold appendixAAverage appendixAPhysicalSubcube
  rw [(measurePreserving_add_right (volume : Measure (Point d)) t).setIntegral_image_emb
    (MeasurableEquiv.addRight t).measurableEmbedding]

/-- Smooth samples have the fixed-scale limit of squared gradient averages on the actual
physical subcubes. -/
theorem tendsto_appendixALattice_subcube_gradient_mean_sq_integral (d k m : ℕ)
    (hkm : k ≤ m) (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (fun N : ℕ => (((3 : ℝ) ^ N)⁻¹)⁻¹ ^ 2 *
      subcubeGradMeanSq (m + N) (0 : Vertex d) (k + N)
        (fun w => f (fun a => ((3 : ℝ) ^ N)⁻¹ * (w a : ℝ)))) atTop
      (𝓝 ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ * ∑ j ∈ cube (m - k) (0 : Vertex d),
        ∑ i : Fin d, (appendixAAverage k (appendixAPhysicalSubcube d k j)
          (partialDeriv i f)) ^ 2)) := by
  simpa only [appendixAAverage_translate_partialDeriv d k _ _ f hf] using
    tendsto_appendixALattice_subcube_gradient_mean_sq d k m hkm f hf

end
end PercolationClusterHomogenization.Continuum
