import PercolationClusterHomogenization.Proofs.Conductance.RHProbEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHEventEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictBadTail

/-!
# The partition `𝓡` of Definition 3.7 and the bad event of Lemma 5.5, with conductances

The weighted version of `rhPartition_of_failureBound` (`GeneralRHPartition.lean`) and of
`exists_measure_cubeRestrictBad_le` (`GeneralRestrictBadTail.lean`). The local family of cubes is
`rhGoodLam lam A₀` of `RHEventEnv.lean`, a function of the open edges which satisfies (2.1)
(`measurableSet_not_mem_rhGoodLam_local`) and the bound (2.2) under the law of the open edges
(`RHFailureBoundEnv`, `rhFailureBoundEnv_holds`). Propositions 2.1 and 2.4
(`partition_estimates_general`, `exists_measure_sum_stoppingSize_gt_le`) apply to it as printed and
give the partition `𝓡` (`RHPartitionLam`) with its minimal scales (`rhPartitionLam_holds`); the
bad event `cubeRestrictBad`, which does not involve the conductances, has probability at most
`C 3^{-βn}` for the law of the open edges (`exists_measure_cubeRestrictBad_le_lam`) and, by the
transport `environmentLaw_map_openEdges`, for the environment law
(`exists_environmentLaw_cubeRestrictBad_le`). No constant changes: the proofs are the unit ones
with `rhGoodLam lam A₀` for `rhGood A₀`.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ}

/-- **The partition `𝓡` of Definition 3.7 with its minimal scales, with conductances**: the unit
`RHPartition` with the family `rhGoodLam lam A₀` of cubes on whose children the reverse Hölder
inequality holds for every environment with the given open edges. -/
def RHPartitionLam (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (p : unitInterval) : Prop :=
  ∃ A₀ : ℝ, ∃ s : Configuration d → Vertex d → ℕ,
    (∀ᵐ ω ∂(latticeBondLaw d p),
      (∀ x, ∀ z ∈ cube (s ω x) x, s ω z = s ω x) ∧
      (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s ω y ≤ s ω x + 1) ∧
      ∀ (k : ℕ) (y : Vertex d), s ω y ≤ k →
        (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ ω) ∧
    ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (y : Vertex d),
      latticeBondLaw d p {ω | (∃ z ∈ enl 1 k y, k < s ω z) ∨
          K * (cube k y).card < ∑ x ∈ cube k y, ((3 : ℝ) ^ s ω x) ^ t} ≤
        ENNReal.ofReal (C * ((3 : ℝ) ^ k)⁻¹ ^ B)

/-- **Definition 3.7 with Propositions 2.1 and 2.4 of Armstrong and Dario** for the local family
`rhGoodLam lam A₀`, in every dimension, from the bound (2.2). -/
theorem rhPartitionLam_of_failureBoundEnv (hd : 0 < d) {lam : Set.Ioc (0 : ℝ) 1}
    {p : unitInterval} {A₀ : ℝ} (hq : RHFailureBoundEnv d lam p A₀) :
    RHPartitionLam d lam p := by
  obtain ⟨C1, c, s0, hC1, hc, hs0, hs1, hfail⟩ := hq
  set μ := latticeBondLaw d p with hμ
  set G : Configuration d → Set (TriadicCube d) := rhGoodLam lam A₀ with hG
  have hGm : ∀ T : TriadicCube d, MeasurableSet {ω | T ∈ G ω} :=
    measurableSet_mem_rhGoodLam (lam := lam) A₀
  have hloc := measurableSet_not_mem_rhGoodLam_local (d := d) (lam := lam) A₀
  obtain ⟨hae, ⟨θ, hθ, hmom⟩, -⟩ := partition_estimates_general hd μ G hGm
    hC1 hc hs0 hfail
  refine ⟨A₀, fun ω => stoppingScale (G ω), ?_, fun t ht => ?_⟩
  · filter_upwards [hae] with ω hu
    exact ⟨fun x z hz => stoppingScale_eq_of_mem_cube hu hz,
      fun x y hxy => stoppingScale_le_of_supDist hu hxy,
      fun k y hk => mem_of_stoppingScale_le hu hk⟩
  -- the moment bound
  set τ : ℕ := ⌈t⌉₊ with hτ
  have htτ : t ≤ τ := Nat.le_ceil t
  obtain ⟨Cfin, Ctot, hCtot, c', hc', hsum⟩ :=
    exists_measure_sum_stoppingSize_gt_le hd p G hGm hloc hC1 hc hs0 hs1 hfail τ
  set s' : ℝ := s0 / ((2 * (d + τ + 1) : ℕ) : ℝ) with hs'
  have hs'0 : 0 < s' := by positivity
  refine ⟨max Cfin 0, le_max_right _ _, fun B => ?_⟩
  obtain ⟨K1, hK1, hK1B⟩ := exists_card_enl_mul_exp_le (d := d) (c := θ⁻¹ ^ s0) (by positivity)
    hs0 B
  obtain ⟨K2, hK2, hK2B⟩ := exists_exp_neg_rpow_le_inv_pow hc' hs'0 B
  refine ⟨2 * K1 + Ctot.toReal * K2, by positivity, fun k y => ?_⟩
  set R : TriadicCube d := ⟨k, idx k y⟩ with hR
  have hverts : R.toIntegerCube.vertices = cube k y := Finset.ext fun x => by
    rw [TriadicCube.mem_toIntegerCube_vertices, mem_triadicCube_idx_iff]
  set N₀ := {ω : Configuration d | ¬ ∀ x : Vertex d,
    ∃! Q : TriadicCube d, x ∈ Q.vertices ∧ Q.IsMaximalStopping (G ω)} with hN₀
  have hN₀0 : μ N₀ = 0 := ae_iff.1 hae
  set E₁ := ⋃ z ∈ enl 1 k y, {ω : Configuration d |
    (3 : ℝ) ^ k < TriadicCube.stoppingSize (G ω) z} with hE₁
  set E₂ := {ω : Configuration d | Cfin * 3 ^ (d * R.scale) <
    ∑ x ∈ R.toIntegerCube.vertices, TriadicCube.stoppingSize (G ω) x ^ τ} with hE₂
  have hsub : {ω | (∃ z ∈ enl 1 k y, k < stoppingScale (G ω) z) ∨
      max Cfin 0 * (cube k y).card < ∑ x ∈ cube k y, ((3 : ℝ) ^ stoppingScale (G ω) x) ^ t} ⊆
      N₀ ∪ (E₁ ∪ E₂) := by
    intro ω hω
    by_cases hu : ∀ x : Vertex d, ∃! Q : TriadicCube d, x ∈ Q.vertices ∧ Q.IsMaximalStopping (G ω)
    · right
      rcases hω with ⟨z, hz, hkz⟩ | hω
      · left
        refine Set.mem_biUnion hz ?_
        change (3 : ℝ) ^ k < TriadicCube.stoppingSize (G ω) z
        rw [stoppingSize_eq_stoppingScale hu]
        exact pow_lt_pow_right₀ (by norm_num) hkz
      · right
        change Cfin * 3 ^ (d * k) < _
        rw [hverts]
        have hcard : ((cube k y).card : ℝ) = (3 : ℝ) ^ (d * k) := by
          rw [card_cube, ← pow_mul, mul_comm]
        have h1 : ∑ x ∈ cube k y, ((3 : ℝ) ^ stoppingScale (G ω) x) ^ t ≤
            ∑ x ∈ cube k y, TriadicCube.stoppingSize (G ω) x ^ τ := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [stoppingSize_eq_stoppingScale hu]
          calc ((3 : ℝ) ^ stoppingScale (G ω) x) ^ t
              ≤ ((3 : ℝ) ^ stoppingScale (G ω) x) ^ (τ : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) htτ
            _ = ((3 : ℝ) ^ stoppingScale (G ω) x) ^ τ := Real.rpow_natCast _ τ
        have h2 : Cfin * (3 : ℝ) ^ (d * k) ≤ max Cfin 0 * ((cube k y).card : ℝ) := by
          rw [hcard]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        linarith
    · left
      exact hu
  have hE₁ : μ E₁ ≤ ENNReal.ofReal (2 * K1 * ((3 : ℝ) ^ k)⁻¹ ^ B) := by
    have hz : ∀ z, μ {ω : Configuration d | (3 : ℝ) ^ k < TriadicCube.stoppingSize (G ω) z} ≤
        ENNReal.ofReal (2 * Real.exp (-(θ⁻¹ ^ s0) * ((3 : ℝ) ^ k) ^ s0)) := by
      intro z
      refine (measure_lt_le_of_exp_rpow_moment μ hθ hs0 (hmom z).1 (hmom z).2
        (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.div_rpow (by positivity) hθ.le, Real.inv_rpow hθ.le]
      apply le_of_eq
      congr 2
      field_simp
    calc μ E₁ ≤ ∑ z ∈ enl 1 k y, μ {ω : Configuration d |
          (3 : ℝ) ^ k < TriadicCube.stoppingSize (G ω) z} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ enl 1 k y, ENNReal.ofReal (2 * Real.exp (-(θ⁻¹ ^ s0) * ((3 : ℝ) ^ k) ^ s0)) :=
          Finset.sum_le_sum fun z _ => hz z
      _ = ENNReal.ofReal (((enl 1 k y).card : ℝ) *
            (2 * Real.exp (-(θ⁻¹ ^ s0) * ((3 : ℝ) ^ k) ^ s0))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [card_enl]
          have := hK1B k
          nlinarith [Real.exp_pos (-(θ⁻¹ ^ s0) * ((3 : ℝ) ^ k) ^ s0)]
  have hE₂ : μ E₂ ≤ ENNReal.ofReal (Ctot.toReal * K2 * ((3 : ℝ) ^ k)⁻¹ ^ B) := by
    refine (hsum R).trans ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal hCtot]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK2B k) ENNReal.toReal_nonneg)
  calc μ _ ≤ μ (N₀ ∪ (E₁ ∪ E₂)) := measure_mono hsub
    _ ≤ μ N₀ + (μ E₁ + μ E₂) := (measure_union_le _ _).trans (add_le_add le_rfl
        (measure_union_le _ _))
    _ ≤ 0 + (ENNReal.ofReal (2 * K1 * ((3 : ℝ) ^ k)⁻¹ ^ B) +
          ENNReal.ofReal (Ctot.toReal * K2 * ((3 : ℝ) ^ k)⁻¹ ^ B)) := by
        rw [hN₀0]
        exact add_le_add le_rfl (add_le_add hE₁ hE₂)
    _ = ENNReal.ofReal ((2 * K1 + Ctot.toReal * K2) * ((3 : ℝ) ^ k)⁻¹ ^ B) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The partition `𝓡` of Definition 3.7 with its minimal scales, with conductances**, in every
dimension `d ≥ 2`, for supercritical bond percolation. -/
theorem rhPartitionLam_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) : RHPartitionLam d lam p := by
  obtain ⟨A₀, hq⟩ := rhFailureBoundEnv_holds hd lam hpc
  exact rhPartitionLam_of_failureBoundEnv (by omega) hq

/-- **The probability of the bad event of the proof of Lemma 5.5 for the law of the open edges,
with the weighted partition** (the unit `exists_measure_cubeRestrictBad_le` with `rhGoodLam`). -/
theorem exists_measure_cubeRestrictBad_le_lam [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ A₀ : ℝ, ∃ s : Configuration d → Vertex d → ℕ,
      (∀ᵐ ω ∂(latticeBondLaw d p),
        (∀ x, ∀ z ∈ cube (s ω x) x, s ω z = s ω x) ∧
        (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s ω y ≤ s ω x + 1) ∧
        ∀ (k : ℕ) (y : Vertex d), s ω y ≤ k →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ ω) ∧
      ∀ τ : ℕ, ∃ Aτ : ℝ, 0 ≤ Aτ ∧ ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 ≤ K ∧ ∀ M β : ℕ,
        ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (U : TriadicCube d) (n : ℕ), 2 * d ≤ n → n < U.scale →
          U.scale ≤ M * n →
            latticeBondLaw d p (cubeRestrictBad s t K τ Aτ U n) ≤ C * (3⁻¹ : ℝ≥0∞) ^ (β * n) := by
  have hd0 : 0 < d := by omega
  obtain ⟨A₀, s, hae, htail⟩ := rhPartitionLam_holds hd lam hpc
  refine ⟨A₀, s, hae, fun τ => ?_⟩
  obtain ⟨Aτ, hAτ, hb⟩ := exists_measure_sum_size_cube_gt_le_pow hd hpc τ
  refine ⟨Aτ, hAτ, fun t ht => ?_⟩
  obtain ⟨K, hK, hB⟩ := htail t ht
  refine ⟨K, hK, fun M β => ?_⟩
  set L := 2 * d * (d * M + β) with hL
  obtain ⟨Ca, hCa, ha⟩ := exists_measure_partitionCube_scale_ge_le_pow hd hpc L
  obtain ⟨Cb, hCb, hb'⟩ := hb L
  obtain ⟨Cc0, hCc0, hc⟩ := hB L
  have hc' : ∀ (k : ℕ) (y : Vertex d), latticeBondLaw d p {ω | (∃ z ∈ enl 1 k y, k < s ω z) ∨
      K * (cube k y).card < ∑ x ∈ cube k y, ((3 : ℝ) ^ s ω x) ^ t} ≤
      ENNReal.ofReal Cc0 * (3⁻¹ : ℝ≥0∞) ^ (L * k) := fun k y => by
    refine (hc k y).trans (le_of_eq ?_)
    rw [ofReal_mul_inv_three_pow Cc0 hCc0 k L, mul_comm k L]
  exact measure_cubeRestrictBad_le hd0 (latticeBondLaw d p) s hCa hCb ENNReal.ofReal_ne_top
    ha hb' hc'

/-- **The bad event of the proof of Lemma 5.5 for the environment law, uniformly**: `A₀`, `s`, `Aτ`, `K`
and `C` are chosen before `P₀`. -/
theorem exists_environmentLaw_cubeRestrictBad_le_unif [NeZero d] {lam : Set.Ioc (0 : ℝ) 1}
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ A₀ : ℝ, ∃ s : Configuration d → Vertex d → ℕ,
      (∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
        ∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
        (∀ x, ∀ z ∈ cube (s (openEdges a) x) x, s (openEdges a) z = s (openEdges a) x) ∧
        (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 →
          s (openEdges a) y ≤ s (openEdges a) x + 1) ∧
        ∀ (k : ℕ) (y : Vertex d), s (openEdges a) y ≤ k →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) ∧
      ∀ τ : ℕ, ∃ Aτ : ℝ, 0 ≤ Aτ ∧ ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 ≤ K ∧ ∀ M β : ℕ,
        ∃ C : ℝ≥0∞, C ≠ ∞ ∧
          ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
          openProbability P₀ = prob → ∀ (U : TriadicCube d) (n : ℕ), 2 * d ≤ n → n < U.scale →
          U.scale ≤ M * n →
            environmentLaw d lam P₀ h.carried {a | openEdges a ∈ cubeRestrictBad s t K τ Aτ U n} ≤
              C * (3⁻¹ : ℝ≥0∞) ^ (β * n) := by
  obtain ⟨A₀, s, hae, hpack⟩ :=
    exists_measure_cubeRestrictBad_le_lam hd lam hpc
  refine ⟨A₀, s, fun P₀ h hp => by subst hp; exact ae_openEdges h.carried hae, fun τ => ?_⟩
  obtain ⟨Aτ, hAτ, htK⟩ := hpack τ
  refine ⟨Aτ, hAτ, fun t ht => ?_⟩
  obtain ⟨K, hK, hMβ⟩ := htK t ht
  refine ⟨K, hK, fun M β => ?_⟩
  obtain ⟨C, hC, hbad⟩ := hMβ M β
  refine ⟨C, hC, fun P₀ h hp U n hn hnm hmn => ?_⟩
  subst hp
  calc environmentLaw d lam P₀ h.carried {a | openEdges a ∈ cubeRestrictBad s t K τ Aτ U n}
      ≤ (environmentLaw d lam P₀ h.carried).map openEdges (cubeRestrictBad s t K τ Aτ U n) :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = latticeBondLaw d (openProbability P₀) (cubeRestrictBad s t K τ Aτ U n) := by
        rw [environmentLaw_map_openEdges h.carried]
    _ ≤ _ := hbad U n hn hnm hmn

/-- **The bad event of the proof of Lemma 5.5 for the environment law**: the same statement for
the preimage of the bad event under `openEdges`, which has at most the probability of the bad event
for the law of the open edges, and the almost sure properties of the partition `s ∘ openEdges`. -/
theorem exists_environmentLaw_cubeRestrictBad_le [NeZero d] {lam : Set.Ioc (0 : ℝ) 1}
    {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀) :
    ∃ A₀ : ℝ, ∃ s : Configuration d → Vertex d → ℕ,
      (∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
        (∀ x, ∀ z ∈ cube (s (openEdges a) x) x, s (openEdges a) z = s (openEdges a) x) ∧
        (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 →
          s (openEdges a) y ≤ s (openEdges a) x + 1) ∧
        ∀ (k : ℕ) (y : Vertex d), s (openEdges a) y ≤ k →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) ∧
      ∀ τ : ℕ, ∃ Aτ : ℝ, 0 ≤ Aτ ∧ ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 ≤ K ∧ ∀ M β : ℕ,
        ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (U : TriadicCube d) (n : ℕ), 2 * d ≤ n → n < U.scale →
          U.scale ≤ M * n →
            environmentLaw d lam P₀ h.carried {a | openEdges a ∈ cubeRestrictBad s t K τ Aτ U n} ≤
              C * (3⁻¹ : ℝ≥0∞) ^ (β * n) := by
  obtain ⟨A₀, s, hae, H⟩ :=
    exists_environmentLaw_cubeRestrictBad_le_unif (lam := lam) h.two_le h.supercritical
  refine ⟨A₀, s, hae P₀ h rfl, fun τ => ?_⟩
  obtain ⟨Aτ, hAτ, H1⟩ := H τ
  refine ⟨Aτ, hAτ, fun t ht => ?_⟩
  obtain ⟨K, hK, H2⟩ := H1 t ht
  refine ⟨K, hK, fun M β => ?_⟩
  obtain ⟨C, hC, H3⟩ := H2 M β
  exact ⟨C, hC, fun U n hn hnm hmn => H3 P₀ h rfl U n hn hnm hmn⟩


end Rigidity.Conductance
