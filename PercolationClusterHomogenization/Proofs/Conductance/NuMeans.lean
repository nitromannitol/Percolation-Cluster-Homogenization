import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLimit
import PercolationClusterHomogenization.Proofs.Conductance.Means
import PercolationClusterHomogenization.Proofs.Partition.Resolution

/-!
# The closure means of `ν` converge to the polarization of the cube limit

For the triadic cube `□_n = ⟨n, 0⟩` centred at the origin and on the partition event,
`ν(□_n, p)` of Definition 4.1 equals the weighted cube formula `envCubeNu` as soon as `□_n` is
resolved by the partition (`envNu_eq_envCubeNu`). Both lie in `[0, d (Σ |p_i|)²]` and `□_n`
fails to be resolved with probability at most `C exp(-c 3ⁿ)` (`exists_measure_not_resolved_le`),
so the means differ by at most `d (Σ |p_i|)² C exp(-c 3ⁿ)`; the theorem states the weaker bound
with `2 d`.
Hence `E[ν(□_n, p)]` converges to `envCubeNuLimit`, whose polarization is `envCubeAhom`
(AD18.tex:2684–2689).
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The means of `ν(□_n, ·)` and of the weighted cube formula differ by at most
`2 d (Σ |p_i|)² C exp(-c 3ⁿ)`. -/
theorem exists_abs_envNuMean_sub_envCubeNuMean_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (n : ℕ) (p : Fin d → ℝ),
      |envNuMean h n p - envCubeNuMean h n p| ≤
        2 * d * (∑ i, |p i|) ^ 2 * (C * Real.exp (-c * (3 : ℝ) ^ n)) := by
  classical
  obtain ⟨C₀, c, hc, hbd⟩ := exists_measure_not_resolved_le h.two_le h.supercritical
  refine ⟨max C₀ 0, c, le_max_right _ _, hc, fun n p => ?_⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set R : TriadicCube d := ⟨n, 0⟩ with hR
  set E : Set (Environment d lam) := openEdges ⁻¹'
    {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} with hE
  have hEμ : μ E ≤ ENNReal.ofReal (max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n)) :=
    calc μ E ≤ μ.map openEdges
          {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} :=
          Measure.le_map_apply measurable_openEdges.aemeasurable _
      _ = latticeBondLaw d (openProbability P₀)
          {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} := by
          rw [hμ, environmentLaw_map_openEdges]
      _ ≤ ENNReal.ofReal (C₀ * Real.exp (-c * (3 : ℝ) ^ n)) := hbd R
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hEreal : μ.real E ≤ max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hEμ
  have hdiff : envNuMean h n p - envCubeNuMean h n p =
      ∫ a : Environment d lam, (envNu a R.toIntegerCube.vertices p - envCubeNu a R p) ∂μ :=
    (integral_sub (integrable_envNu h R p) (integrable_envCubeNu h.carried R p)).symm
  have hvanish : ∀ᵐ a ∂μ, a ∉ E →
      envNu a R.toIntegerCube.vertices p - envCubeNu a R p = 0 := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a ha haE
    have hres : PartitionResolved (openEdges a) R := fun z hz => by
      by_contra hlt
      exact haE ⟨z, hz, not_le.1 hlt⟩
    rw [envNu_eq_envCubeNu hd ha hres p, sub_self]
  have hM : ∀ a : Environment d lam, ‖envNu a R.toIntegerCube.vertices p - envCubeNu a R p‖ ≤
      d * (∑ i, |p i|) ^ 2 := by
    intro a
    rw [Real.norm_eq_abs, abs_le]
    have h1 := envNu_nonneg a R.toIntegerCube.vertices p
    have h2 := envNu_le a R.toIntegerCube.vertices p
    have h3 := envCubeNu_nonneg a R p
    have h4 := envCubeNu_le a R p
    constructor <;> linarith
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := E)
    (f := fun a => envNu a R.toIntegerCube.vertices p - envCubeNu a R p)
    (lt_of_le_of_lt hEμ ENNReal.ofReal_lt_top) fun a _ => hM a
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hvanish, ← hdiff, Real.norm_eq_abs] at hnorm
  have hM0 : 0 ≤ (d : ℝ) * (∑ i, |p i|) ^ 2 := by positivity
  refine hnorm.trans ?_
  calc (d : ℝ) * (∑ i, |p i|) ^ 2 * μ.real E
      ≤ d * (∑ i, |p i|) ^ 2 * (max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left hEreal hM0
    _ ≤ 2 * d * (∑ i, |p i|) ^ 2 * (max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n)) := by
        have : 0 ≤ max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n) :=
          mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
        nlinarith [mul_nonneg hM0 this]

/-- The means `E[ν(□_n, p)]` converge to the limit `envCubeNuLimit`. -/
theorem tendsto_envNuMean_envCubeNuLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (p : Fin d → ℝ) :
    Tendsto (fun n => envNuMean h n p) atTop (𝓝 (envCubeNuLimit h p)) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := exists_abs_envNuMean_sub_envCubeNuMean_le h
  have hexp : Tendsto (fun n : ℕ => Real.exp (-c * (3 : ℝ) ^ n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop_of_neg
        (neg_neg_of_pos hc))
  have hzero : Tendsto (fun n => envNuMean h n p - envCubeNuMean h n p) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa only [mul_zero] using
        (hexp.const_mul C).const_mul (2 * d * (∑ i, |p i|) ^ 2))
    rw [Real.norm_eq_abs]
    exact hbd n p
  have := hzero.add (tendsto_envCubeNuLimit h p)
  simpa only [sub_add_cancel, zero_add] using this

/-- The means `E[ν(□_n, p)]` converge to `½ p · (envCubeAhom h) p`. -/
theorem tendsto_envNuMean_envCubeAhom [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (p : Fin d → ℝ) :
    Tendsto (fun n => envNuMean h n p) atTop (𝓝 (1 / 2 * (p ⬝ᵥ (envCubeAhom h *ᵥ p)))) := by
  have heq : envCubeNuLimit h p = 1 / 2 * (p ⬝ᵥ (envCubeAhom h *ᵥ p)) := by
    rw [envCubeNuLimit_eq_envCubeAhom]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← heq]
  exact tendsto_envNuMean_envCubeNuLimit h p

end Rigidity.Conductance
