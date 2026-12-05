import PercolationClusterHomogenization.Proofs.Conductance.CubeMuConvergence
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMeasurable
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.Integrability
import PercolationClusterHomogenization.Proofs.Conductance.Means
import PercolationClusterHomogenization.Proofs.Partition.Resolution

/-!
# The closure mean of `-μ` and the resolved-cube integral

For the triadic cube `□_n = ⟨n, 0⟩` the closure mean `E[-μ(□_n, q)]` (`envNegMuMean`,
AD18.tex:2696) and the integral `E[1{P, □_n res} (-μ(□_n, q))]` of the weighted cube formula
differ only on the event `E` that the partition event fails or the partition does not resolve
`□_n` (`envMu_eq_envCubeMu` on the event of resolution); the failure of the partition event is a
null set, so `P(E)` is the probability that `□_n` is not resolved. There `μ` has no
deterministic bound uniform in the environment, but it has
the pointwise majorant `|μ(□_n, q)| ≤ (Σ|q_i|)² G` with
`G = (d/λ) C₃² |□_n|⁻¹ ∑_{z ∈ □_n} size(𝒫(z))^{3d-2}` (`abs_envMu_le`). By the Cauchy–Schwarz
inequality for sums and the moments of the partition sizes,
`E[G²] ≤ (d/λ)² C₃⁴ · 2 (6d-4)! θ^{6d-4}` uniformly in `n`; Young's inequality
`G 1_E ≤ (ε G² + 1_E / ε) / 2` with
`ε = exp(-(c/2) 3ⁿ)` and the bound `P(E) ≤ C exp(-c 3ⁿ)` of `exists_measure_not_resolved_le`
give the difference at most `(Σ|q_i|)² C' exp(-(c/2) 3ⁿ)`; the rate is `c/2`. The integral is
`envCubeMuMean` (`envCubeMuMean_eq_integral`), so the closure means of `-μ` converge to
`envCubeMuLimit` (`tendsto_envNegMuMean_envCubeMuLimit`).
No unit comparison exists: in the unit-conductance files the cube means are defined directly from
the resolved cube.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The closure mean `E[-μ(□_n, q)]` and the integral of the weighted cube formula on the event
that `□_n` is resolved differ by at most `(Σ|q_i|)² C exp(-c 3ⁿ)`, where `c` is half the rate of
`exists_measure_not_resolved_le`. -/
theorem exists_abs_envNegMuMean_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (n : ℕ) (q : Fin d → ℝ),
      |envNegMuMean h n q - ∫ a, (if PartitionEvent (openEdges a) ∧
          PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
          -envCubeMu a (⟨n, 0⟩ : TriadicCube d) q else 0) ∂(environmentLaw d lam P₀ h.carried)| ≤
        (∑ i, |q i|) ^ 2 * (C * Real.exp (-c * (3 : ℝ) ^ n)) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C₀, c, hc, hbd⟩ := exists_measure_not_resolved_le h.two_le h.supercritical
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le h.two_le h.supercritical
  set τ : ℕ := 2 * (2 * (d - 1) + d) with hτ
  set M : ℝ := 2 * (τ.factorial : ℝ) * θ ^ τ with hM
  set k0 : ℝ := ((d : ℝ) / lam) * coarseGradConstant d ^ 2 with hk0
  have hk00 : 0 ≤ k0 := by positivity
  have hM0 : 0 ≤ M := by positivity
  set C₁ : ℝ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  refine ⟨(k0 ^ 2 * M + C₁) / 2, c / 2, by positivity, by positivity, fun n q => ?_⟩
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set R : TriadicCube d := ⟨n, 0⟩ with hR
  set S := R.toIntegerCube.vertices with hS
  set Q : ℝ := (∑ i, |q i|) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hcard : (S.card : ℝ) = R.latticeVolume := R.card_toIntegerCube_vertices
  have hN : 0 < (S.card : ℝ) := by rw [hcard]; exact R.latticeVolume_pos
  have hne : S.Nonempty := Finset.card_pos.1 (by exact_mod_cast hN)
  set N : ℝ := (S.card : ℝ) with hNdef
  set x : ℝ := (3 : ℝ) ^ n with hx
  -- the bad event
  set E : Set (Environment d lam) :=
    {a | ¬ (PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) R)} with hE
  have hEm : MeasurableSet E := (measurableSet_envPartitionEvent_resolved R).compl
  set ind : Environment d lam → ℝ := fun a => if PartitionEvent (openEdges a) ∧
    PartitionResolved (openEdges a) R then -envCubeMu a R q else 0 with hind
  -- measure of the bad event
  have hEμ : μ E ≤ ENNReal.ofReal (C₁ * Real.exp (-c * x)) := by
    have hnull : μ {a | ¬ PartitionEvent (openEdges a)} = 0 :=
      ae_iff.1 (ae_partitionEvent_environmentLaw h)
    have hsub : E ⊆ (openEdges ⁻¹'
        {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale}) ∪
        {a | ¬ PartitionEvent (openEdges a)} := by
      intro a ha
      by_cases hP : PartitionEvent (openEdges a)
      · left
        simp only [hE, Set.mem_setOf_eq, not_and] at ha
        have := ha hP
        simp only [PartitionResolved, not_forall, not_le] at this
        obtain ⟨z, hz, hlt⟩ := this
        exact ⟨z, hz, hlt⟩
      · exact Or.inr hP
    calc μ E ≤ μ (openEdges ⁻¹'
          {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale}) +
          μ {a | ¬ PartitionEvent (openEdges a)} := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (C₀ * Real.exp (-c * x)) + 0 := by
          rw [hnull]
          refine add_le_add ?_ le_rfl
          calc _ ≤ μ.map openEdges
                {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} :=
                Measure.le_map_apply measurable_openEdges.aemeasurable _
            _ = latticeBondLaw d (openProbability P₀)
                {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} := by
                rw [hμ, environmentLaw_map_openEdges]
            _ ≤ _ := hbd R
      _ ≤ _ := by
          rw [add_zero]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hEreal : μ.real E ≤ C₁ * Real.exp (-c * x) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁0 (Real.exp_pos _).le) hEμ
  -- the difference is the integral of `-μ` over the bad event
  have hint : Integrable (fun a => -envMu a S q) μ := (integrable_envMu h R q).fun_neg
  set f : Environment d lam → ℝ := E.indicator (fun a => -envMu a S q) with hf
  have hfint : Integrable f μ := hint.indicator hEm
  have hind_eq : ∀ a, ind a = -envMu a S q - f a := by
    intro a
    by_cases hP : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) R
    · have haE : a ∉ E := fun hh => hh hP
      simp only [hind, hf, if_pos hP, Set.indicator_of_notMem haE, sub_zero]
      rw [envMu_eq_envCubeMu hd hP.1 hP.2]
    · have haE : a ∈ E := hP
      simp only [hind, hf, if_neg hP, Set.indicator_of_mem haE, sub_self]
  have hind_int : Integrable ind μ := by
    have := hint.sub hfint
    convert this using 1
    funext a
    exact hind_eq a
  have hdiff : envNegMuMean h n q - ∫ a, ind a ∂μ = ∫ a, f a ∂μ := by
    unfold envNegMuMean
    rw [← integral_sub hint hind_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [hind_eq a, sub_sub_cancel]
  -- the majorant
  set ε : ℝ := Real.exp (-(c / 2) * x) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hεε : Real.exp (-c * x) = ε * ε := by
    rw [hε, ← Real.exp_add]
    congr 1
    ring
  set W : Configuration d → ℝ := fun ω => partitionSizeSum ω S τ with hW
  have hWint : Integrable W (latticeBondLaw d (openProbability P₀)) := (hmom τ S).1
  have hWle : ∫ ω, W ω ∂(latticeBondLaw d (openProbability P₀)) ≤ M * N := (hmom τ S).2
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => partitionSizeSum_nonneg S τ
  set B : Environment d lam → ℝ := fun a => Q / 2 * (ε * (k0 ^ 2 / N) * W (openEdges a) +
    ε⁻¹ * E.indicator (1 : Environment d lam → ℝ) a) with hB
  have hW1 : Integrable (fun a : Environment d lam => W (openEdges a)) μ :=
    integrable_comp_openEdges h hWint
  have hI1 : Integrable (E.indicator (1 : Environment d lam → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hBint : Integrable B μ :=
    (((hW1.const_mul (ε * (k0 ^ 2 / N))).add (hI1.const_mul ε⁻¹)).const_mul (Q / 2))
  have hfB : ∀ᵐ a ∂μ, ‖f a‖ ≤ B a := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a ha
    have hI0 : 0 ≤ E.indicator (1 : Environment d lam → ℝ) a := by
      by_cases haE : a ∈ E
      · rw [Set.indicator_of_mem haE]; exact zero_le_one
      · rw [Set.indicator_of_notMem haE]
    have hBnn : 0 ≤ B a := by
      have := hW0 (openEdges a)
      simp only [hB]
      positivity
    by_cases haE : a ∈ E
    · have hfa : f a = -envMu a S q := Set.indicator_of_mem haE _
      have hBa : B a = Q / 2 * (ε * (k0 ^ 2 / N) * W (openEdges a) + ε⁻¹ * 1) := by
        simp only [hB, Set.indicator_of_mem haE, Pi.one_apply]
      rw [hfa, hBa, Real.norm_eq_abs, abs_neg]
      have hb := abs_envMu_le hd ha hne (IntegerCube.latticeConnected R.toIntegerCube) q
      set T : ℝ := partitionSizeSum (openEdges a) S (2 * (d - 1) + d) with hT
      have hT0 : 0 ≤ T := partitionSizeSum_nonneg S _
      have hG : ((d : ℝ) / lam) * Q * coarseGradConstant d ^ 2 * T / N = Q * (k0 * T / N) := by
        simp only [hk0]; ring
      rw [hG] at hb
      set G : ℝ := k0 * T / N with hG0
      have hT2 : T ^ 2 ≤ N * W (openEdges a) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
          (fun z => TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^
            (2 * (d - 1) + d))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        refine hcs.trans (le_of_eq ?_)
        simp only [hW, hτ, partitionSizeSum, ← pow_mul, mul_comm (2 * (d - 1) + d) 2, hNdef]
      have hG2 : G ^ 2 ≤ k0 ^ 2 * W (openEdges a) / N := by
        calc G ^ 2 = k0 ^ 2 * T ^ 2 / N ^ 2 := by rw [hG0]; ring
          _ ≤ k0 ^ 2 * (N * W (openEdges a)) / N ^ 2 := by gcongr
          _ = k0 ^ 2 * W (openEdges a) / N := by field_simp
      have hy := two_mul_mul_le_add_div hε0 G 1
      have hε2 : ε * G ^ 2 ≤ ε * (k0 ^ 2 * W (openEdges a) / N) :=
        mul_le_mul_of_nonneg_left hG2 hε0.le
      calc |envMu a S q| ≤ Q * G := hb
        _ ≤ Q * ((ε * (k0 ^ 2 * W (openEdges a) / N) + ε⁻¹ * 1) / 2) :=
            mul_le_mul_of_nonneg_left (by
              simp only [one_pow, mul_one, one_div] at hy
              linarith) hQ0
        _ = _ := by ring
    · have : f a = 0 := by simp only [hf, Set.indicator_of_notMem haE]
      rw [this, norm_zero]
      exact hBnn
  have hBeq : ∫ a, B a ∂μ = Q / 2 * (ε * (k0 ^ 2 / N) * ∫ a, W (openEdges a) ∂μ +
      ε⁻¹ * μ.real E) := by
    simp only [hB]
    rw [integral_const_mul, integral_add (hW1.const_mul _) (hI1.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator_one hEm]
  have hWμ : ∫ a, W (openEdges a) ∂μ ≤ M * N := by
    rw [hμ, integral_comp_openEdges h hWint]
    exact hWle
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hBint hfB).trans ?_
  rw [hBeq]
  have h1 : ε * (k0 ^ 2 / N) * ∫ a, W (openEdges a) ∂μ ≤ ε * (k0 ^ 2 / N) * (M * N) :=
    mul_le_mul_of_nonneg_left hWμ (by positivity)
  have h2 : ε⁻¹ * μ.real E ≤ ε⁻¹ * (C₁ * (ε * ε)) := by
    rw [← hεε]
    exact mul_le_mul_of_nonneg_left hEreal (inv_nonneg.2 hε0.le)
  calc Q / 2 * (ε * (k0 ^ 2 / N) * ∫ a, W (openEdges a) ∂μ + ε⁻¹ * μ.real E)
      ≤ Q / 2 * (ε * (k0 ^ 2 / N) * (M * N) + ε⁻¹ * (C₁ * (ε * ε))) := by gcongr
    _ = Q * ((k0 ^ 2 * M + C₁) / 2 * ε) := by field_simp
    _ = _ := by rw [hε]

/-- `envCubeMuMean` is the integral of `1{P, □_n res} (-μ(□_n, q))`, a nonnegative function. -/
theorem envCubeMuMean_eq_integral [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (q : Fin d → ℝ) :
    envCubeMuMean h n q = ∫ a, (if PartitionEvent (openEdges a) ∧
        PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
        -envCubeMu a (⟨n, 0⟩ : TriadicCube d) q else 0) ∂(environmentLaw d lam P₀ h.carried) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have heq : (fun a : Environment d lam => if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
        -envCubeMu a (⟨n, 0⟩ : TriadicCube d) q else 0) = fun a =>
      (if PartitionEvent (openEdges a) ∧
        PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
        ENNReal.ofReal (-envCubeMu a (⟨n, 0⟩ : TriadicCube d) q) else 0).toReal := by
    funext a
    split_ifs with ha
    · exact (ENNReal.toReal_ofReal (neg_nonneg.2 (envCubeMu_nonpos hd ha.1 ha.2 q))).symm
    · rfl
  rw [heq, integral_toReal (measurable_envCubeMu_indicator (lam := lam)
    (⟨n, 0⟩ : TriadicCube d) q).aemeasurable
    (Filter.Eventually.of_forall fun a => by split_ifs <;> simp)]
  rfl

/-- The closure mean of `-μ` and `envCubeMuMean` differ by at most
`(Σ|q_i|)² C exp(-c 3ⁿ)`. -/
theorem exists_abs_envNegMuMean_sub_envCubeMuMean_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (n : ℕ) (q : Fin d → ℝ),
      |envNegMuMean h n q - envCubeMuMean h n q| ≤
        (∑ i, |q i|) ^ 2 * (C * Real.exp (-c * (3 : ℝ) ^ n)) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := exists_abs_envNegMuMean_sub_le h
  refine ⟨C, c, hC, hc, fun n q => ?_⟩
  rw [envCubeMuMean_eq_integral]
  exact hbd n q

/-- The closure means `E[-μ(□_n, q)]` converge to `envCubeMuLimit`. -/
theorem tendsto_envNegMuMean_envCubeMuLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (q : Fin d → ℝ) :
    Tendsto (fun n => envNegMuMean h n q) atTop (𝓝 (envCubeMuLimit h q)) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := exists_abs_envNegMuMean_sub_envCubeMuMean_le h
  have hexp : Tendsto (fun n : ℕ => Real.exp (-c * (3 : ℝ) ^ n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop_of_neg
        (neg_neg_of_pos hc))
  have hzero : Tendsto (fun n => envNegMuMean h n q - envCubeMuMean h n q) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa only [mul_zero] using (hexp.const_mul C).const_mul ((∑ i, |q i|) ^ 2))
    rw [Real.norm_eq_abs]
    exact hbd n q
  have := hzero.add (tendsto_envCubeMuLimit h q)
  simpa only [sub_add_cancel, zero_add] using this

end Rigidity.Conductance
