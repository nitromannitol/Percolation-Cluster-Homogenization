import PercolationClusterHomogenization.Proofs.Conductance.CubeMuNuComparison
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuSubadditiveError
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments

/-!
# The expected error in the subadditivity of `μ` on triadic cubes of `ℤ^d` with conductances

The weighted analogue of `Proofs/Cluster/GeneralMuSubadditiveMoments.lean`. By the deterministic
bound `sum_envCubeMu_subcubes_sub_le`, the error in the subadditivity of `μ` between a resolved
cube `U` and its subcubes of scale `n` is at most `K |q|₁² (t A + B / t) / 2`, with
`A = ∑_{z ∈ U} size(z)^{2d-2}`, `B = ∑_{z ∈ U} size(z)^{2d} 1{z exceptional}` and
`K = envMuSubaddConst d lam`. The sizes and the exceptional events are functions of the occupied
edges `openEdges a`, so their moments are the unit ones under
`latticeBondLaw d (openProbability P₀)` (`integral_comp_openEdges`): `E[A] ≤ C |U|`,
`E[B] ≤ C |U| 3^{-n/2}` (Young's inequality with the expected number of exceptional vertices), and
with `t = 3^{-n/4}` the expected error is at most
`C |q|₁² |U| 3^{-n/4}` (Armstrong and Dario, Lemma 4.8, (4.32), in expectation;
`exists_lintegral_sum_envCubeMu_subcubes_sub_le`). Only the constant changes with respect to the
unit statement: `K = envMuSubaddConst d lam` carries the factor `λ⁻²` of
`sum_envCubeMu_subcubes_sub_le`, so the constant `C` of the conclusion depends on `λ` through
`envMuSubaddConst d lam`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The expected error in the subadditivity of `μ`** (Armstrong and Dario, Lemma 4.8, (4.32), in
expectation, with conductances): the unit statement under the environment law; the constant `C`
now depends on `λ` (through `envMuSubaddConst d lam`). -/
theorem exists_lintegral_sum_envCubeMu_subcubes_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ q : Fin d → ℝ,
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
              (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
                envCubeMu a (triadicCubeAt n x) q else 0) -
            envCubeMu a U q * U.latticeVolume) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |q i|) ^ 2 * U.latticeVolume / √(√((3 : ℝ) ^ n))) := by
  have hd := h.two_le
  have hpc := h.supercritical
  have hd0 : 0 < d := by omega
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  obtain ⟨C₁, c₁, C₂, hC₁, hc₁, hC₂, hEM⟩ := exists_sum_measure_exceptionalMajorant_le hd hpc
  set M₁ : ℝ := 2 * ((2 * (d - 1)).factorial : ℝ) * θ ^ (2 * (d - 1)) with hM₁
  set M₄ : ℝ := 2 * ((2 * (2 * d)).factorial : ℝ) * θ ^ (2 * (2 * d)) with hM₄
  set M' : ℝ := M₄ + C₁ / c₁ + C₂ with hM'
  set K := envMuSubaddConst d lam with hK
  have hK0 : 0 ≤ K := envMuSubaddConst_nonneg d lam
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hM₄0 : 0 ≤ M₄ := by positivity
  have hM'0 : 0 ≤ M' := by positivity
  refine ⟨K * (M₁ + M') / 2, by positivity, fun U n hn q => ?_⟩
  set μ := latticeBondLaw d (openProbability P₀) with hμ
  set S := U.toIntegerCube.vertices with hSdef
  have hcard : (S.card : ℝ) = U.latticeVolume := U.card_toIntegerCube_vertices
  have hvol := U.latticeVolume_pos
  set Qs := (∑ i, |q i|) ^ 2 with hQs
  have hQs0 : 0 ≤ Qs := by positivity
  set X := √((3 : ℝ) ^ n) with hXdef
  set Y := √X with hYdef
  have hX : 0 < X := Real.sqrt_pos.2 (by positivity)
  have hY : 0 < Y := Real.sqrt_pos.2 hX
  have hXY : X = Y ^ 2 := (Real.sq_sqrt hX.le).symm
  have h3X : (3 : ℝ) ^ n = X ^ 2 := (Real.sq_sqrt (by positivity)).symm
  set t := 1 / Y with ht
  have ht0 : 0 < t := by positivity
  set lm := 1 / X with hlm
  have hlm0 : 0 < lm := by positivity
  -- measurability and integrability
  have hsm := measurable_stoppingSize_goodCubes (d := d)
  have hEMm : ∀ z, MeasurableSet {ω : Configuration d | ExceptionalMajorant ω n z} :=
    fun z => measurableSet_exceptionalMajorant n z
  have hA_int : Integrable (fun ω => partitionSizeSum ω S (2 * (d - 1))) μ := (hmom _ S).1
  have hA_le : ∫ ω, partitionSizeSum ω S (2 * (d - 1)) ∂μ ≤ M₁ * U.latticeVolume := by
    rw [← hcard]; exact (hmom _ S).2
  have hA4_int : Integrable (fun ω => partitionSizeSum ω S (2 * (2 * d))) μ := (hmom _ S).1
  have hA4_le : ∫ ω, partitionSizeSum ω S (2 * (2 * d)) ∂μ ≤ M₄ * U.latticeVolume := by
    rw [← hcard]; exact (hmom _ S).2
  have hind_int : ∀ z, Integrable
      ({ω : Configuration d | ExceptionalMajorant ω n z}.indicator 1) μ :=
    fun z => (integrable_const (1 : ℝ)).indicator (hEMm z)
  have hE_int : Integrable (fun ω => ∑ z ∈ S,
      {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator (1 : Configuration d → ℝ) ω)
      μ := integrable_finsetSum _ fun z _ => hind_int z
  have hE_eq : ∫ ω, (∑ z ∈ S, {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω) ∂μ =
      ∑ z ∈ S, (μ {ω : Configuration d | ExceptionalMajorant ω n z}).toReal := by
    rw [integral_finsetSum _ fun z _ => hind_int z]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_indicator_one (hEMm z), measureReal_def]
  have hE_le : ∑ z ∈ S, (μ {ω : Configuration d | ExceptionalMajorant ω n z}).toReal ≤
      U.latticeVolume * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2) := by
    rw [← h3X]; exact hEM U n hn
  have hind01 : ∀ ω z, 0 ≤ {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω ∧ {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω ≤ 1 := by
    intro ω z
    by_cases h : ω ∈ {ω' : Configuration d | ExceptionalMajorant ω' n z}
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  -- Young's inequality for the exceptional sum
  have hB_pt : ∀ ω, exceptionalSizeSum ω S n ≤
      (lm * partitionSizeSum ω S (2 * (2 * d)) + (∑ z ∈ S,
        {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
          (1 : Configuration d → ℝ) ω) / lm) / 2 := by
    intro ω
    unfold exceptionalSizeSum partitionSizeSum
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun z _ => ?_
    set a := TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * d)
    set b := {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω
    have hb2 : b ^ 2 = b := by
      rcases hind01 ω z with ⟨h0, h1⟩
      by_cases h : ω ∈ {ω' : Configuration d | ExceptionalMajorant ω' n z}
      · simp only [b, Set.indicator_of_mem h, Pi.one_apply, one_pow]
      · simp only [b, Set.indicator_of_notMem h, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    have ha2 : TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * (2 * d)) = a ^ 2 := by
      rw [← pow_mul, mul_comm (2 * d) 2]
    have h := two_mul_mul_le_add_div hlm0 a b
    rw [hb2] at h
    rw [ha2]
    linarith
  have hB_meas : Measurable fun ω => exceptionalSizeSum ω S n := by
    unfold exceptionalSizeSum
    exact Finset.measurable_sum _ fun z _ =>
      ((hsm z).pow_const _).mul (measurable_one.indicator (hEMm z))
  have hB_nonneg : ∀ ω, 0 ≤ exceptionalSizeSum ω S n := fun ω =>
    Finset.sum_nonneg fun z _ => mul_nonneg (pow_nonneg (stoppingSize_goodCubes_nonneg ω z) _)
      (hind01 ω z).1
  have hB_int : Integrable (fun ω => exceptionalSizeSum ω S n) μ := by
    refine (hA4_int.const_mul (lm / 2) |>.add (hE_int.const_mul (1 / (2 * lm)))).mono'
      hB_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hB_nonneg ω)]
    refine (hB_pt ω).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    field_simp
  have hB_le : ∫ ω, exceptionalSizeSum ω S n ∂μ ≤ U.latticeVolume * M' / X := by
    have h1 : ∫ ω, exceptionalSizeSum ω S n ∂μ ≤ ∫ ω, (lm / 2 * partitionSizeSum ω S (2 * (2 * d)) +
        1 / (2 * lm) * ∑ z ∈ S, {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
          (1 : Configuration d → ℝ) ω) ∂μ := by
      refine integral_mono hB_int ((hA4_int.const_mul _).add (hE_int.const_mul _)) fun ω => ?_
      refine (hB_pt ω).trans (le_of_eq ?_)
      field_simp
    rw [integral_add (hA4_int.const_mul _) (hE_int.const_mul _), integral_const_mul,
      integral_const_mul, hE_eq] at h1
    have hxe : X * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2) ≤ (C₁ / c₁ + C₂) / X := by
      have h2 := mul_exp_neg_mul_sq_le hc₁ hX
      have e1 : X * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2) =
          C₁ * (X * Real.exp (-c₁ * X ^ 2)) + C₂ / X := by field_simp
      have e2 : (C₁ / c₁ + C₂) / X = C₁ * (1 / (c₁ * X)) + C₂ / X := by field_simp
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left h2 hC₁
      linarith
    calc ∫ ω, exceptionalSizeSum ω S n ∂μ
        ≤ lm / 2 * ∫ ω, partitionSizeSum ω S (2 * (2 * d)) ∂μ +
          1 / (2 * lm) * ∑ z ∈ S, (μ {ω : Configuration d | ExceptionalMajorant ω n z}).toReal :=
          h1
      _ ≤ lm / 2 * (M₄ * U.latticeVolume) +
          1 / (2 * lm) * (U.latticeVolume * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2)) := by
          gcongr
      _ = U.latticeVolume * (M₄ / X + X * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2)) / 2 := by
          rw [hlm]
          field_simp
      _ ≤ U.latticeVolume * (M₄ / X + (C₁ / c₁ + C₂) / X) / 2 := by gcongr
      _ ≤ U.latticeVolume * M' / X := by
          rw [hM']
          have : U.latticeVolume * (M₄ / X + (C₁ / c₁ + C₂) / X) / 2 =
              U.latticeVolume * (M₄ + C₁ / c₁ + C₂) / X / 2 := by
            field_simp
            ring
          rw [this]
          have h0 : 0 ≤ U.latticeVolume * (M₄ + C₁ / c₁ + C₂) / X := by positivity
          linarith

  -- the pointwise bound on the environment
  have hpt : ∀ a : Environment d lam, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) U then
      ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
          (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
            envCubeMu a (triadicCubeAt n x) q else 0) -
        envCubeMu a U q * U.latticeVolume) else 0) ≤
      ENNReal.ofReal (K * Qs * (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) S n / t) / 2) := by
    intro a
    split_ifs with hh
    · apply ENNReal.ofReal_le_ofReal
      refine (sum_envCubeMu_subcubes_sub_le hd0 hh.1 hh.2 hn q ht0).trans (le_of_eq ?_)
      unfold partitionSizeSum exceptionalSizeSum
      congr 4
      · exact Finset.sum_congr rfl fun z _ => by rw [stoppingSize_goodCubes_eq hh.1 z]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [stoppingSize_goodCubes_eq hh.1 z]
        by_cases hz : ExceptionalMajorant (openEdges a) n z
        · rw [if_pos hz, Set.indicator_of_mem
            (show openEdges a ∈ {ω' | ExceptionalMajorant ω' n z} from hz), Pi.one_apply]
        · rw [if_neg hz, Set.indicator_of_notMem
            (show openEdges a ∉ {ω' | ExceptionalMajorant ω' n z} from hz)]
    · exact zero_le
  have hf_int : Integrable (fun ω => K * Qs * (t * partitionSizeSum ω S (2 * (d - 1)) +
      exceptionalSizeSum ω S n / t) / 2) μ :=
    (((hA_int.const_mul t).add (hB_int.div_const t)).const_mul (K * Qs)).div_const 2
  have hf0 : ∀ ω, 0 ≤ K * Qs * (t * partitionSizeSum ω S (2 * (d - 1)) +
      exceptionalSizeSum ω S n / t) / 2 := fun ω => by
    have hA0 : 0 ≤ partitionSizeSum ω S (2 * (d - 1)) := Finset.sum_nonneg fun z _ =>
      pow_nonneg (stoppingSize_goodCubes_nonneg ω z) _
    have := hB_nonneg ω
    positivity
  have hf_int' := integrable_comp_openEdges h hf_int
  calc _ ≤ ∫⁻ a, ENNReal.ofReal (K * Qs * (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) S n / t) / 2) ∂(environmentLaw d lam P₀ h.carried) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ a, K * Qs * (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) S n / t) / 2 ∂(environmentLaw d lam P₀ h.carried)) :=
        (ofReal_integral_eq_lintegral_ofReal hf_int' (ae_of_all _ fun a => hf0 _)).symm
    _ = ENNReal.ofReal (∫ ω, K * Qs * (t * partitionSizeSum ω S (2 * (d - 1)) +
        exceptionalSizeSum ω S n / t) / 2 ∂μ) :=
        congrArg ENNReal.ofReal (integral_comp_openEdges h hf_int)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div, integral_const_mul, integral_add (hA_int.const_mul t)
          (hB_int.div_const t), integral_const_mul, integral_div]
        calc K * Qs * (t * ∫ ω, partitionSizeSum ω S (2 * (d - 1)) ∂μ +
              (∫ ω, exceptionalSizeSum ω S n ∂μ) / t) / 2
            ≤ K * Qs * (t * (M₁ * U.latticeVolume) + U.latticeVolume * M' / X / t) / 2 := by
              gcongr
          _ = K * (M₁ + M') / 2 * Qs * U.latticeVolume / Y := by
              rw [ht, hXY]
              field_simp

end Rigidity.Conductance
