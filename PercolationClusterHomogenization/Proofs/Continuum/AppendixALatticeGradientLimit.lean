import PercolationClusterHomogenization.Proofs.Continuum.AppendixADifferenceQuotient
import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeRiemannLimit
import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeBoundary

/-!
# Limits of sampled coordinate differences

Uniform approximation on lattice centers passes to normalized lattice means.
-/

open MeasureTheory Set Filter LatticeProb.Percolation Rigidity.Percolation
  Rigidity.Proofs.Multiscale
open scoped BigOperators Topology

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- Uniformly small errors on finite sets have small normalized sums. -/
theorem tendsto_normalized_finset_sum_of_uniform_error {α : Type*}
    (s : ℕ → Finset α) (e : ℕ → α → ℝ)
    (he : ∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ s N, |e N x| ≤ ε) :
    Tendsto (fun N => ((s N).card : ℝ)⁻¹ * ∑ x ∈ s N, e N x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (he (ε / 2) (half_pos hε))
  refine ⟨N₀, fun N hN => ?_⟩
  have hs : |∑ x ∈ s N, e N x| ≤ ((s N).card : ℝ) * (ε / 2) := by
    calc
      _ ≤ ∑ x ∈ s N, |e N x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ s N, ε / 2 := Finset.sum_le_sum (hN₀ N hN)
      _ = _ := by simp
  have hn : 0 ≤ ((s N).card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hcard : ((s N).card : ℝ)⁻¹ * (s N).card ≤ 1 := by
    by_cases h : (s N).card = 0
    · simp [h]
    · have hc : ((s N).card : ℝ) ≠ 0 := by exact_mod_cast h
      rw [inv_mul_cancel₀ hc]
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hn]
  calc
    _ ≤ ((s N).card : ℝ)⁻¹ * (((s N).card : ℝ) * (ε / 2)) :=
      mul_le_mul_of_nonneg_left hs hn
    _ = (((s N).card : ℝ)⁻¹ * (s N).card) * (ε / 2) := by ring
    _ ≤ ε / 2 := by nlinarith
    _ < ε := half_lt_self hε

/-- The physical center of every lattice vertex is in the closed physical cube. -/
theorem latticeCenter_mem_closedBall (d m N : ℕ) (z : Vertex d)
    (hz : z ∈ cube (m + N) (0 : Vertex d)) :
    (fun i => ((3 : ℝ) ^ N)⁻¹ * (z i : ℝ)) ∈
      Metric.closedBall 0 ((3 : ℝ) ^ m / 2) := by
  have hz' : z ∈ (originCube d (m + N)).toIntegerCube.vertices := hz
  have hx := latticeCenter_mem_appendixAHalfOpenCube d m N z hz'
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(hx i).1, le_of_lt (hx i).2⟩

/-- The normalized mean of physical coordinate quotients converges to the mean partial
 derivative. -/
theorem tendsto_appendixALattice_coordinate_mean (d m : ℕ) (i : Fin d)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (fun N : ℕ =>
      ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ z ∈ cube (m + N) 0,
          (f ((fun j => ((3 : ℝ) ^ N)⁻¹ * (z j : ℝ)) +
            ((3 : ℝ) ^ N)⁻¹ • Pi.single i 1) -
            f (fun j => ((3 : ℝ) ^ N)⁻¹ * (z j : ℝ))) / ((3 : ℝ) ^ N)⁻¹)
      atTop (𝓝 (appendixAAverage m (appendixACube d m) (partialDeriv i f))) := by
  let h : ℕ → ℝ := fun N => ((3 : ℝ) ^ N)⁻¹
  let c : ℕ → Vertex d → Point d := fun N z j => h N * (z j : ℝ)
  let q : ℕ → Vertex d → ℝ := fun N z =>
    (f (c N z + h N • Pi.single i 1) - f (c N z)) / h N
  have hu := tendstoUniformlyOn_triadic_coordinate_difference d m i f hf
  have he : ∀ ε > 0, ∀ᶠ N in atTop, ∀ z ∈ cube (m + N) (0 : Vertex d),
      |q N z - partialDeriv i f (c N z)| ≤ ε := by
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu ε hε] with N hN z hz
    have hc := latticeCenter_mem_closedBall d m N z hz
    have hm : ∀ j, |c N z j| ≤ (3 : ℝ) ^ m / 2 := by
      have hh : ‖c N z‖ ≤ (3 : ℝ) ^ m / 2 := by
        simpa only [Metric.mem_closedBall, dist_zero_right, c, h] using hc
      intro j
      exact (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (c N z) j).trans hh)
    have hb := hN (c N z) hm
    exact le_of_lt (by simpa only [Real.dist_eq, abs_sub_comm, q, h] using hb)
  have herr := tendsto_normalized_finset_sum_of_uniform_error
    (fun N => cube (m + N) (0 : Vertex d))
    (fun N z => q N z - partialDeriv i f (c N z)) he
  have hd : Continuous (partialDeriv i f) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hr := tendsto_appendixALattice_mean d m (partialDeriv i f) hd.continuousOn
  change Tendsto (fun N : ℕ =>
    ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
      ∑ z ∈ cube (m + N) 0, partialDeriv i f (c N z)) atTop
      (𝓝 (appendixAAverage m (appendixACube d m) (partialDeriv i f))) at hr
  have hs := herr.add hr
  simpa only [Pi.add_apply, add_zero, Finset.sum_sub_distrib, mul_sub, sub_add_cancel, zero_add,
    c, h, q] using hs


/-- The squared forward coordinate quotients converge uniformly on the physical cube. -/
theorem tendstoUniformlyOn_triadic_coordinate_difference_sq (d m : ℕ) (i : Fin d)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    TendstoUniformlyOn
      (fun N x => ((f (x + (((3 : ℝ) ^ N)⁻¹) • Pi.single i 1) - f x) /
        ((3 : ℝ) ^ N)⁻¹) ^ 2) (fun x => (partialDeriv i f x) ^ 2) atTop
      {x : Point d | ∀ j, |x j| ≤ (3 : ℝ) ^ m / 2} := by
  have hd : Continuous (partialDeriv i f) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hk := (isCompact_closedBall (0 : Point d) ((3 : ℝ) ^ m / 2)).image_of_continuousOn
    hd.continuousOn
  obtain ⟨B, hB, hbound⟩ := hk.isBounded.exists_pos_norm_le
  have hu := tendstoUniformlyOn_triadic_coordinate_difference d m i f hf
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  let δ := min 1 (ε / (2 * B + 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hu δ hδ] with N hN x hx
  have hxball : x ∈ Metric.closedBall (0 : Point d) ((3 : ℝ) ^ m / 2) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    simpa only [Real.norm_eq_abs] using hx j
  have hp : |partialDeriv i f x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hbound _ (Set.mem_image_of_mem _ hxball)
  let q := (f (x + (((3 : ℝ) ^ N)⁻¹) • Pi.single i 1) - f x) /
    ((3 : ℝ) ^ N)⁻¹
  let p := partialDeriv i f x
  have he : |q - p| < δ := by
    simpa only [Real.dist_eq, abs_sub_comm, q, p] using hN x hx
  have he1 : |q - p| ≤ 1 := le_trans (le_of_lt he) (min_le_left _ _)
  have hp' : |p| ≤ B := hp
  have hq : |q| ≤ B + 1 := by
    have ht := abs_add_le (q - p) p
    have : |q| ≤ |q - p| + |p| := by simpa only [sub_add_cancel] using ht
    linarith
  have hsum : |q + p| ≤ 2 * B + 1 := by
    have := abs_add_le q p
    linarith
  have hprod : |q - p| * |q + p| ≤ δ * (2 * B + 1) :=
    mul_le_mul (le_of_lt he) hsum (abs_nonneg _) hδ.le
  have hsmall : δ * (2 * B + 1) < ε := by
    have hδ' : δ ≤ ε / (2 * B + 2) := min_le_right _ _
    have hc : 0 < 2 * B + 2 := by positivity
    have hm := (le_div_iff₀ hc).mp hδ'
    nlinarith
  rw [Real.dist_eq, abs_sub_comm]
  change |q ^ 2 - p ^ 2| < ε
  rw [show q ^ 2 - p ^ 2 = (q - p) * (q + p) by ring, abs_mul]
  exact lt_of_le_of_lt hprod hsmall


/-- Uniform convergence on the physical cube passes to centered lattice means, including
means with the positive coordinate boundary edges omitted. -/
theorem tendsto_appendixALattice_edge_mean_of_uniform (d m : ℕ) (i : Fin d)
    (F : ℕ → Point d → ℝ) (g : Point d → ℝ) (hg : Continuous g)
    (hF : TendstoUniformlyOn F g atTop
      {x : Point d | ∀ j, |x j| ≤ (3 : ℝ) ^ m / 2}) :
    Tendsto (fun N : ℕ =>
      ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ z ∈ cube (m + N) 0,
          if z + unitVec i ∈ cube (m + N) 0 then
            F N (fun j => ((3 : ℝ) ^ N)⁻¹ * (z j : ℝ)) else 0)
      atTop (𝓝 (appendixAAverage m (appendixACube d m) g)) := by
  let c : ℕ → Vertex d → Point d := fun N z j => ((3 : ℝ) ^ N)⁻¹ * (z j : ℝ)
  have hc (N : ℕ) (z : Vertex d) (hz : z ∈ cube (m + N) (0 : Vertex d)) :
      ∀ j, |c N z j| ≤ (3 : ℝ) ^ m / 2 := by
    have hb := latticeCenter_mem_closedBall d m N z hz
    have hn : ‖c N z‖ ≤ (3 : ℝ) ^ m / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, c] using hb
    intro j
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (c N z) j).trans hn
  have hu := Metric.tendstoUniformlyOn_iff.mp hF
  have he : ∀ ε > 0, ∀ᶠ N in atTop, ∀ z ∈ cube (m + N) (0 : Vertex d),
      |F N (c N z) - g (c N z)| ≤ ε := by
    intro ε hε
    filter_upwards [hu ε hε] with N hN z hz
    exact le_of_lt (by simpa only [Real.dist_eq, abs_sub_comm] using hN (c N z) (hc N z hz))
  have herr := tendsto_normalized_finset_sum_of_uniform_error
    (fun N => cube (m + N) (0 : Vertex d)) (fun N z => F N (c N z) - g (c N z)) he
  have hr := tendsto_appendixALattice_mean d m g hg.continuousOn
  change Tendsto (fun N : ℕ => ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
    ∑ z ∈ cube (m + N) 0, g (c N z)) atTop
      (𝓝 (appendixAAverage m (appendixACube d m) g)) at hr
  have hmean : Tendsto (fun N : ℕ => ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
      ∑ z ∈ cube (m + N) 0, F N (c N z)) atTop
      (𝓝 (appendixAAverage m (appendixACube d m) g)) := by
    have ht := herr.add hr
    simpa only [Finset.sum_sub_distrib, mul_sub, sub_add_cancel, zero_add] using ht
  have hk := (isCompact_closedBall (0 : Point d) ((3 : ℝ) ^ m / 2)).image_of_continuousOn
    hg.continuousOn
  obtain ⟨B, hB, hbound⟩ := hk.isBounded.exists_pos_norm_le
  have hb : ∀ᶠ N in atTop, ∀ z ∈ cube (m + N) (0 : Vertex d), |F N (c N z)| ≤ B + 1 := by
    filter_upwards [he 1 zero_lt_one] with N hN z hz
    have hg' : |g (c N z)| ≤ B := by
      have hz' := latticeCenter_mem_closedBall d m N z hz
      simpa only [Real.norm_eq_abs, c] using hbound _ (Set.mem_image_of_mem g hz')
    have ht := abs_add_le (F N (c N z) - g (c N z)) (g (c N z))
    have hh : |F N (c N z)| ≤ |F N (c N z) - g (c N z)| + |g (c N z)| := by
      simpa only [sub_add_cancel] using ht
    linarith [hN z hz]
  have hedge := tendsto_cube_mean_sub_edge_mean m i (fun N z => F N (c N z)) (B + 1) hb
  have ht := hmean.sub hedge
  simpa only [sub_zero, sub_sub_cancel, c] using ht

/-- The positive-edge means of squared coordinate quotients converge to the mean of the
squared partial derivative. -/
theorem tendsto_appendixALattice_coordinate_energy (d m : ℕ) (i : Fin d)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (fun N : ℕ =>
      ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ z ∈ cube (m + N) 0,
          if z + unitVec i ∈ cube (m + N) 0 then
            ((f ((fun j => ((3 : ℝ) ^ N)⁻¹ * (z j : ℝ)) +
              ((3 : ℝ) ^ N)⁻¹ • Pi.single i 1) -
              f (fun j => ((3 : ℝ) ^ N)⁻¹ * (z j : ℝ))) / ((3 : ℝ) ^ N)⁻¹) ^ 2
          else 0) atTop
      (𝓝 (appendixAAverage m (appendixACube d m) (fun x => (partialDeriv i f x) ^ 2))) := by
  have hd : Continuous (partialDeriv i f) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  let F : ℕ → Point d → ℝ := fun N x =>
    ((f (x + ((3 : ℝ) ^ N)⁻¹ • Pi.single i 1) - f x) / ((3 : ℝ) ^ N)⁻¹) ^ 2
  let g : Point d → ℝ := fun x => (partialDeriv i f x) ^ 2
  have hF : TendstoUniformlyOn F g atTop
      {x : Point d | ∀ j, |x j| ≤ (3 : ℝ) ^ m / 2} :=
    tendstoUniformlyOn_triadic_coordinate_difference_sq d m i f hf
  have hg : Continuous g := hd.pow 2
  have ht := tendsto_appendixALattice_edge_mean_of_uniform d m i F g hg hF
  exact ht

end
end PercolationClusterHomogenization.Continuum
