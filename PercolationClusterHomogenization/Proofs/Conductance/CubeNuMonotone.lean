import PercolationClusterHomogenization.Proofs.Conductance.CubeNuSubadditiveError
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuMonotone

/-!
# Approximate monotonicity of the expectation of `ν` in the scale with conductances

For conductances in `{0} ∪ [λ, 1]` with the standing assumptions `SourceAssumptions`, and triadic
cubes `V`, `U` of scales `n ≤ m`,

`E[ν(U, p)] ≤ E[ν(V, p)] + C |p|₁² 3^{-n/2}`.

The weighted analogue of `Proofs/Percolation/GeneralDim/CubeNuMonotone.lean`. The subadditivity of
`ν` with the exceptional vertices (`envCubeNu_mul_latticeVolume_le_sum_add`, with the constant
`3^d / 2` in place of the unit one `3^d / 4`, because the weighted energy bound is `2 |U| ν` with
`ν ≤ d |p|₁²` and `d ≤ 3^d`) is integrated with `s = 3^{n/2}`; the expectation of
`ν` is the same on all cubes of one scale (`integral_envCubeNu_eq_of_scale_eq`), and the expected
number of exceptional vertices is bounded through the occupied edges, which have the Bernoulli bond
law (`environmentLaw_exceptionalMajorant`), by the unit bound
`exists_sum_measure_exceptionalMajorant_le` for the law `latticeBondLaw d (openProbability P₀)`.
This is Armstrong and Dario, (4.49) (AD18.tex:2602), in every dimension `d ≥ 2`, with the rate
`3^{-n/2}` in place of their `3^{-n}`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The probability of the exceptional majorant under the environment law is the one under the
Bernoulli law of the occupied edges. -/
theorem environmentLaw_exceptionalMajorant {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (n : ℕ) (x : Vertex d) :
    environmentLaw d lam P₀ hP₀ {a | ExceptionalMajorant (openEdges a) n x} =
      latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x} := by
  rw [← environmentLaw_map_openEdges hP₀,
    Measure.map_apply measurable_openEdges (measurableSet_exceptionalMajorant n x)]
  rfl

/-- **Approximate monotonicity of the weighted `E[ν]` in the scale**, for a free parameter
`s > 0`. -/
theorem integral_envCubeNu_le_of_scale_le_aux [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {U V : TriadicCube d} (hn : V.scale ≤ U.scale)
    (p : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) ≤
      ∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
        (s * (∑ x ∈ U.toIntegerCube.vertices,
          (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω V.scale x}).toReal) /
            U.latticeVolume + 1 / s) := by
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set μ := environmentLaw d lam P₀ h.carried
  set n := V.scale
  have hd0 : 0 < d := by have := h.two_le; omega
  have hmeas : ∀ x, MeasurableSet {a : Environment d lam | ExceptionalMajorant (openEdges a) n x} :=
    fun x => (measurableSet_exceptionalMajorant n x).preimage measurable_openEdges
  obtain ⟨G', hG'⟩ : ∃ G' : Environment d lam → ℝ, G' = fun a => ∑ x ∈ U.toIntegerCube.vertices,
      {a | ExceptionalMajorant (openEdges a) n x}.indicator 1 a := ⟨_, rfl⟩
  have hInd : ∀ x, Integrable ({a : Environment d lam |
      ExceptionalMajorant (openEdges a) n x}.indicator (1 : Environment d lam → ℝ)) μ := fun x =>
    (integrable_const (1 : ℝ)).indicator (hmeas x)
  have hGint : Integrable G' μ := by
    rw [hG']
    exact integrable_finsetSum _ fun x _ => hInd x
  have hGval : ∫ a, G' a ∂μ = ∑ x ∈ U.toIntegerCube.vertices,
      (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal := by
    rw [hG']
    beta_reduce
    rw [integral_finsetSum _ fun x _ => hInd x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_one (hmeas x), measureReal_def, environmentLaw_exceptionalMajorant]
  have hK0 : 0 ≤ 3 ^ d / 2 * (∑ i, |p i|) ^ 2 := by positivity
  have hpoint : ∀ᵐ a ∂μ, envCubeNu a U p * U.latticeVolume ≤
      ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p +
        3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (s * G' a + U.latticeVolume / s) := by
    filter_upwards [ae_openEdges h.carried (ae_partitionEvent h.two_le h.supercritical)]
      with a hP
    have h1 := envCubeNu_mul_latticeVolume_le_sum_add hd0 hP hn p hs
    have hGle : subcubeExceptionalCount (openEdges a) U n ≤ G' a := by
      have e : ∑ x ∈ U.toIntegerCube.vertices,
          {a | ExceptionalMajorant (openEdges a) n x}.indicator 1 a =
          ((U.toIntegerCube.vertices.filter fun x => ExceptionalMajorant (openEdges a) n x).card :
            ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
        split_ifs <;> simp
      rw [hG']
      beta_reduce
      rw [subcubeExceptionalCount, e]
      exact_mod_cast Finset.card_le_card fun x hx => by
        obtain ⟨hxC, hxe⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_filter _ hxC,
          exceptionalMajorant_of_isSubcubeExceptional hP hxe⟩
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGle hs.le) hK0
    nlinarith
  have hint_l : Integrable (fun a => envCubeNu a U p * U.latticeVolume) μ :=
    (integrable_envCubeNu h.carried U p).mul_const _
  have hint_s : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
      envCubeNu a (triadicCubeAt n x) p) μ :=
    integrable_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p
  have hint_G : Integrable (fun a => 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
      (s * G' a + U.latticeVolume / s)) μ :=
    ((hGint.const_mul s).add (integrable_const _)).const_mul _
  have hint_r : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
      envCubeNu a (triadicCubeAt n x) p + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
        (s * G' a + U.latticeVolume / s)) μ := hint_s.add hint_G
  have hmono := integral_mono_ae hint_l hint_r hpoint
  have hL : ∫ a, envCubeNu a U p * U.latticeVolume ∂μ =
      (∫ a, envCubeNu a U p ∂μ) * U.latticeVolume := integral_mul_const _ _
  have hS : ∫ a, ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p ∂μ =
      U.latticeVolume * ∫ a, envCubeNu a V p ∂μ := by
    rw [integral_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p,
      Finset.sum_congr rfl fun x _ => integral_envCubeNu_eq_of_scale_eq h.carried
        (scale_triadicCubeAt n x).symm p, Finset.sum_const, nsmul_eq_mul,
      U.card_toIntegerCube_vertices]
  have hGs : Integrable (fun a => s * G' a) μ := hGint.const_mul s
  have hG : ∫ a, 3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (s * G' a + U.latticeVolume / s) ∂μ =
      3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (s * ∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
          U.latticeVolume / s) := by
    rw [integral_const_mul, integral_add hGs (integrable_const _), integral_const_mul, hGval,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [hL, integral_add hint_s hint_G, hS, hG] at hmono
  have hvol := U.latticeVolume_pos
  rw [← sub_nonneg] at hmono ⊢
  have e : ∫ a, envCubeNu a V p ∂μ + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
      (s * (∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
          U.latticeVolume + 1 / s) -
      ∫ a, envCubeNu a U p ∂μ =
      (U.latticeVolume * ∫ a, envCubeNu a V p ∂μ + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
        (s * ∑ x ∈ U.toIntegerCube.vertices,
          (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
            U.latticeVolume / s) -
        (∫ a, envCubeNu a U p ∂μ) * U.latticeVolume) / U.latticeVolume := by
    field_simp
  rw [e]
  exact div_nonneg hmono hvol.le

/-- **Approximate monotonicity of the weighted `E[ν]` in the scale** (Armstrong and Dario, (4.49),
AD18.tex:2602, in every dimension `d ≥ 2`, with the rate `3^{-n/2}`). -/
theorem exists_integral_envCubeNu_le_of_scale_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V : TriadicCube d) (p : Fin d → ℝ), V.scale ≤ U.scale →
      ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) +
          C * (∑ i, |p i|) ^ 2 / √3 ^ V.scale := by
  obtain ⟨C₁, c₁, C₂, hC₁, hc₁, hC₂, hsum⟩ :=
    exists_sum_measure_exceptionalMajorant_le h.two_le h.supercritical
  set C₃ := (Nat.factorial 1 : ℝ) / (c₁ / 2) ^ 1
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨3 ^ d / 2 * (C₁ * C₃ + C₂ + 1), by positivity, fun U V p hn => ?_⟩
  set n := V.scale
  set t := √3 ^ n with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ^ 2 = (3 : ℝ) ^ n := by
    rw [ht, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h1 := integral_envCubeNu_le_of_scale_le_aux h hn p ht0
  have hb := hsum U n hn
  have hvol := U.latticeVolume_pos
  have hexp : (3 : ℝ) ^ n * Real.exp (-c₁ * (3 : ℝ) ^ n) ≤ C₃ := by
    have h2 := pow_mul_exp_neg_le 1 hc₁ (by positivity : (0 : ℝ) ≤ 3 ^ n)
    rw [pow_one] at h2
    have h3 : Real.exp (-(c₁ / 2) * (3 : ℝ) ^ n) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < c₁ / 2 * (3 : ℝ) ^ n := by positivity
      linarith)
    calc (3 : ℝ) ^ n * Real.exp (-c₁ * (3 : ℝ) ^ n)
        ≤ C₃ * Real.exp (-(c₁ / 2) * (3 : ℝ) ^ n) := h2
      _ ≤ C₃ * 1 := mul_le_mul_of_nonneg_left h3 hC₃
      _ = C₃ := mul_one _
  have hratio : t * (∑ x ∈ U.toIntegerCube.vertices,
      (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
        U.latticeVolume + 1 / t ≤ (C₁ * C₃ + C₂ + 1) / t := by
    have h4 : t * (∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
          U.latticeVolume ≤ t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      rw [div_le_iff₀ hvol]
      linarith
    have h5 : t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) ≤
        (C₁ * C₃ + C₂) / t := by
      rw [le_div_iff₀ ht0]
      have e : t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) * t =
          C₁ * ((3 : ℝ) ^ n * Real.exp (-c₁ * (3 : ℝ) ^ n)) + C₂ := by
        rw [show t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) * t =
          t ^ 2 * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) by ring, ht2]
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hexp hC₁
      linarith
    have e2 : (C₁ * C₃ + C₂) / t + 1 / t = (C₁ * C₃ + C₂ + 1) / t := by ring
    linarith
  have hK0 : 0 ≤ 3 ^ d / 2 * (∑ i, |p i|) ^ 2 := by positivity
  calc ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried)
      ≤ ∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) +
          3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
          (t * (∑ x ∈ U.toIntegerCube.vertices,
            (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
              U.latticeVolume + 1 / t) := h1
    _ ≤ ∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) +
          3 ^ d / 2 * (∑ i, |p i|) ^ 2 * ((C₁ * C₃ + C₂ + 1) / t) := by gcongr
    _ = _ := by ring

end Rigidity.Conductance
