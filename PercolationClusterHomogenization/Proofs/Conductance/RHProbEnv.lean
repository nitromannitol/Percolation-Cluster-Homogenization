import PercolationClusterHomogenization.Proofs.Conductance.RHScalesEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHProb

/-!
# The failure bound of the local reverse Hölder cubes, with conductances

The weighted version of the second half of `Proofs/Cluster/GeneralRHProb.lean`: the bound (2.2) of
Armstrong and Dario for the local family of cubes on which the reverse Hölder inequality holds
(Lemma 3.6 and (3.12)). A cube `T` of scale `n` is in `rhGoodLam lam A₀ ω` as soon as the partition
cubes of the vertices of `3T` have scale at most `n - 3` and
`∑_{3T'} partitionReach^{2d(d+2)} ≤ C_G |3T'|` for every child `T'` (`rhCubeLam_of_scales` on each
child). Both conditions are events of the open edges only, and their probabilities are bounded by
the conductance-free tail bounds of the unit file (`exists_measure_partitionCube_scale_ge_le`,
`exists_measure_sum_reach_enl_gt_le`), under the Bernoulli bond law of the open edges.

* `rhFailureBoundEnv_holds_with_exponent`: for every `λ`, under the bond law `latticeBondLaw d p`
  with `𝔭_c < p`, there are `A₀`, `C₁`, `c` with `P[T ∉ rhGoodLam lam A₀] ≤ C₁ exp(-c (3ⁿ)^s)`,
  `s = rhConcExp d`, for all triadic cubes `T` of scale `n`; here
  `A₀ = rhConst d CS (3^d C_G) / λ` depends on `λ` through the factor `λ⁻¹` of
  `rhCubeLam_of_scales` only.
* `rhFailureBoundEnv_environmentLaw`: the same statement under `environmentLaw d lam P₀ h.carried`
  for the event `{a | T ∉ rhGoodLam lam A₀ (openEdges a)}`, by the transport
  `environmentLaw_map_openEdges`.

The proof is that of `rhFailureBound_holds_with_exponent`, with `rhGood` replaced by `rhGoodLam lam`
and `rhCube_of_scales` by `rhCubeLam_of_scales`; the unit declarations `rhConcExp`,
`rhConcExp_pos`, `rhConcExp_le_one` and `triadicCube_eq_idx_center'` are reused.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.Section5
open scoped BigOperators Classical ENNReal

variable {d : ℕ}

/-- **The bound (2.2) for the local reverse Hölder cubes with conductances** (Armstrong and Dario,
Lemma 3.6 and (3.12)), under the bond law of the open edges. -/
theorem rhFailureBoundEnv_holds_with_exponent [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ A₀ C1 c : ℝ, 0 ≤ C1 ∧ 0 < c ∧ ∀ T : TriadicCube d,
      latticeBondLaw d p {ω | T ∉ rhGoodLam lam A₀ ω} ≤
        ENNReal.ofReal (C1 * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ rhConcExp d)) := by
  obtain ⟨CS, hCS, hRH⟩ := rhCubeLam_of_scales (lam := lam) hd
  obtain ⟨a, ha, hcell⟩ := exists_measure_partitionCube_scale_ge_le hd hpc
  obtain ⟨CG, hCG, Cb, b, hCb, hb, hreach⟩ := exists_measure_sum_reach_enl_gt_le hd hpc
  set A₀ := rhConst d CS (3 ^ d * CG) / (lam : ℝ) with hA₀
  set Kd : ℝ := (Nat.factorial d : ℝ) / (a / 2) ^ d with hKd
  have hKd' : 0 ≤ Kd := by positivity
  refine ⟨A₀, 2 * (3 ^ d * Kd) + Cb, min (a / 2) b, by positivity,
    lt_min (by positivity) hb, fun T => ?_⟩
  rcases Nat.eq_zero_or_pos T.scale with h0 | hpos
  · have hempty : {ω : Configuration d | T ∉ rhGoodLam lam A₀ ω} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not, rhGoodLam]
      intro k hk
      omega
    rw [hempty, measure_empty]
    exact zero_le
  obtain ⟨k, hk⟩ : ∃ k, T.scale = k + 1 := ⟨T.scale - 1, by omega⟩
  set n := T.scale with hn
  set c : Vertex d := T.center with hc
  have hT := triadicCube_eq_idx_center' T
  set S₁ := {ω : Configuration d | ¬ PartitionEvent ω} with hS₁
  set S₂ := ⋃ z ∈ enl 1 n c, {ω : Configuration d |
    PartitionEvent ω ∧ n ≤ (partitionCube ω z).scale + 2} with hS₂
  set S₃ := {ω : Configuration d | ENNReal.ofReal CG * 3 ^ ((n + 1) * d) <
    ∑ z ∈ enl 1 n c, partitionReach ω z ^ (2 * d * (d + 2))} with hS₃
  have hsub : {ω : Configuration d | T ∉ rhGoodLam lam A₀ ω} ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro ω hω
    by_contra hnot
    simp only [hS₁, hS₂, hS₃, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or,
      not_not, not_exists, not_and, not_le, not_lt] at hnot
    obtain ⟨⟨hP, hcells⟩, hsum⟩ := hnot
    apply hω
    intro k' hk' x hx
    have hkk : k' = k := by omega
    subst hkk
    have hxc : x ∈ cube n c := by
      rw [hT] at hx
      exact mem_triadicCube_idx_iff.1 hx
    have henl : enl 1 k' x ⊆ enl 1 n c :=
      (enl_subset_enl (by omega : k' ≤ n) 1 x).trans (enl_eq_of_mem hxc).le
    refine hRH (CG := 3 ^ d * CG) (by positivity) ω hP k' x (fun z hz => ?_) ?_
    · have := hcells z (henl hz) hP
      omega
    · refine (Finset.sum_le_sum_of_subset henl).trans (hsum.trans (le_of_eq ?_))
      rw [ENNReal.ofReal_mul (by positivity), hk, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, show (k' + 1 + 1) * d = d + (k' + 1) * d by ring, pow_add]
      ring
  have h2 : latticeBondLaw d p S₂ ≤
      ENNReal.ofReal (2 * (3 ^ d * Kd) * Real.exp (-(a / 2) * (3 : ℝ) ^ n)) := by
    calc latticeBondLaw d p S₂ ≤ ∑ z ∈ enl 1 n c, latticeBondLaw d p {ω : Configuration d |
          PartitionEvent ω ∧ n ≤ (partitionCube ω z).scale + 2} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ enl 1 n c, ENNReal.ofReal (2 * Real.exp (-a * (3 : ℝ) ^ n)) :=
          Finset.sum_le_sum fun z _ => hcell n z
      _ = ENNReal.ofReal (((3 : ℝ) ^ (n + 1)) ^ d * (2 * Real.exp (-a * (3 : ℝ) ^ n))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, card_enl,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h9 := pow_mul_exp_neg_le d ha (by positivity : (0 : ℝ) ≤ 3 ^ n)
          rw [← hKd] at h9
          have e : ((3 : ℝ) ^ (n + 1)) ^ d = 3 ^ d * ((3 : ℝ) ^ n) ^ d := by
            rw [pow_succ, mul_pow, mul_comm]
          rw [e]
          calc 3 ^ d * ((3 : ℝ) ^ n) ^ d * (2 * Real.exp (-a * (3 : ℝ) ^ n))
              = 2 * 3 ^ d * (((3 : ℝ) ^ n) ^ d * Real.exp (-a * (3 : ℝ) ^ n)) := by ring
            _ ≤ 2 * 3 ^ d * (Kd * Real.exp (-(a / 2) * (3 : ℝ) ^ n)) :=
                mul_le_mul_of_nonneg_left h9 (by positivity)
            _ = _ := by ring
  have h1 : latticeBondLaw d p S₁ = 0 := ae_iff.1 (ae_partitionEvent hd hpc)
  have hY : ((3 : ℝ) ^ n) ^ rhConcExp d ≤ (3 : ℝ) ^ n := by
    calc ((3 : ℝ) ^ n) ^ rhConcExp d ≤ ((3 : ℝ) ^ n) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (rhConcExp_le_one d)
      _ = (3 : ℝ) ^ n := Real.rpow_one _
  have hY0 : 0 ≤ ((3 : ℝ) ^ n) ^ rhConcExp d := by positivity
  have hm1 : min (a / 2) b ≤ a / 2 := min_le_left _ _
  have hm2 : min (a / 2) b ≤ b := min_le_right _ _
  have hm0 : 0 ≤ min (a / 2) b := le_min (by positivity) hb.le
  have he1 : Real.exp (-(a / 2) * (3 : ℝ) ^ n) ≤
      Real.exp (-min (a / 2) b * ((3 : ℝ) ^ n) ^ rhConcExp d) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul hm1 hY hY0 (by positivity)
    linarith
  have he2 : Real.exp (-b * ((3 : ℝ) ^ n) ^ rhConcExp d) ≤
      Real.exp (-min (a / 2) b * ((3 : ℝ) ^ n) ^ rhConcExp d) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right hm2 hY0
    linarith
  calc latticeBondLaw d p {ω | T ∉ rhGoodLam lam A₀ ω}
      ≤ latticeBondLaw d p (S₁ ∪ S₂ ∪ S₃) := measure_mono hsub
    _ ≤ latticeBondLaw d p S₁ + latticeBondLaw d p S₂ + latticeBondLaw d p S₃ :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 0 + ENNReal.ofReal (2 * (3 ^ d * Kd) * Real.exp (-(a / 2) * (3 : ℝ) ^ n)) +
          ENNReal.ofReal (Cb * Real.exp (-b * ((3 : ℝ) ^ n) ^ rhConcExp d)) := by
        rw [h1]
        exact add_le_add (add_le_add le_rfl h2) (hreach n c)
    _ = ENNReal.ofReal (2 * (3 ^ d * Kd) * Real.exp (-(a / 2) * (3 : ℝ) ^ n) +
          Cb * Real.exp (-b * ((3 : ℝ) ^ n) ^ rhConcExp d)) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ 2 * (3 ^ d * Kd))
        have := mul_le_mul_of_nonneg_left he2 hCb
        nlinarith

/-- The bound (2.2) for the weighted local reverse Hölder cubes. -/
def RHFailureBoundEnv (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (p : unitInterval) (A₀ : ℝ) : Prop :=
  ∃ C1 c s0 : ℝ, 0 ≤ C1 ∧ 0 < c ∧ 0 < s0 ∧ s0 ≤ 1 ∧ ∀ T : TriadicCube d,
    latticeBondLaw d p {ω | T ∉ rhGoodLam lam A₀ ω} ≤
      ENNReal.ofReal (C1 * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s0))

/-- The weighted reverse Hölder cube failure bound in existential-exponent form. -/
theorem rhFailureBoundEnv_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ A₀ : ℝ, RHFailureBoundEnv d lam p A₀ := by
  obtain ⟨A₀, C1, c, hC1, hc, hfail⟩ := rhFailureBoundEnv_holds_with_exponent hd lam hpc
  exact ⟨A₀, C1, c, rhConcExp d, hC1, hc, rhConcExp_pos d, rhConcExp_le_one d, hfail⟩

/-- **The bound (2.2) under the law of the environment, uniformly**: `A₀`, `C₁`, `c` are chosen before `P₀`. -/
theorem rhFailureBoundEnv_environmentLaw_unif [NeZero d] {lam : Set.Ioc (0 : ℝ) 1}
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ A₀ C1 c : ℝ, 0 ≤ C1 ∧ 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ T : TriadicCube d,
      environmentLaw d lam P₀ h.carried {a | T ∉ rhGoodLam lam A₀ (openEdges a)} ≤
        ENNReal.ofReal (C1 * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ rhConcExp d)) := by
  obtain ⟨A₀, C1, c, hC1, hc, hfail⟩ :=
    rhFailureBoundEnv_holds_with_exponent hd lam hpc
  refine ⟨A₀, C1, c, hC1, hc, fun P₀ h hp T => ?_⟩
  subst hp
  calc environmentLaw d lam P₀ h.carried {a | T ∉ rhGoodLam lam A₀ (openEdges a)}
      = environmentLaw d lam P₀ h.carried
          (openEdges ⁻¹' {ω : Configuration d | T ∉ rhGoodLam lam A₀ ω}) := rfl
    _ ≤ (environmentLaw d lam P₀ h.carried).map openEdges
          {ω : Configuration d | T ∉ rhGoodLam lam A₀ ω} :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = latticeBondLaw d (openProbability P₀) {ω | T ∉ rhGoodLam lam A₀ ω} := by
        rw [environmentLaw_map_openEdges h.carried]
    _ ≤ _ := hfail T

/-- **The bound (2.2) under the law of the environment**: for the event
`{a | T ∉ rhGoodLam lam A₀ (openEdges a)}`, which depends on the open edges only. -/
theorem rhFailureBoundEnv_environmentLaw [NeZero d] {lam : Set.Ioc (0 : ℝ) 1}
    {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀) :
    ∃ A₀ C1 c : ℝ, 0 ≤ C1 ∧ 0 < c ∧ ∀ T : TriadicCube d,
      environmentLaw d lam P₀ h.carried {a | T ∉ rhGoodLam lam A₀ (openEdges a)} ≤
        ENNReal.ofReal (C1 * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ rhConcExp d)) := by
  obtain ⟨A₀, C1, c, hC1, hc, H⟩ :=
    rhFailureBoundEnv_environmentLaw_unif (lam := lam) h.two_le h.supercritical
  exact ⟨A₀, C1, c, hC1, hc, H P₀ h rfl⟩


end Rigidity.Conductance
