import PercolationClusterHomogenization.Proofs.Conductance.SubaddTailMainEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuStationary

/-!
# Proposition 5.2 with conductances on every triadic cube

The weighted version of the first part of `Proofs/Cluster/GeneralBoundN.lean`: the tails of
`exists_envCubeSubaddGood_tail_of_decay` on the cubes `□_m` at the origin extend to every triadic
cube (`exists_envCubeSubaddGood_tail_cube_of_decay`). On the good event of the stationary local
versions (`CubeStatGood (openEdges a) V`, probability at least `1 - 2 C exp(-c 3^{scale V})` by
`exists_measure_not_envCubeStatGood_le`), `μ(V, ·)` and `ν(V, ·)` are the values on `□_{scale V}`
at the environment translated by `-center V` (`envCubeSubaddGood_of_statGood`), and the
environment law is translation invariant (`measurePreserving_envTranslation`). The constants
`K`, `κ`, `s` are those of the origin tail; only `c` and `K'` change. There is no change in the
dependence on the conductances.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}

/-- The environment law of a source assumption. -/
local notation "envP " h:max => environmentLaw _ _ _ (SourceAssumptions.carried h)

/-- **Transport of Proposition 5.2 by a translation** on the good event of the stationary local
versions, with conductances. -/
theorem envCubeSubaddGood_of_statGood [NeZero d] (h : SourceAssumptions d lam P₀)
    {a : Environment d lam} {V : TriadicCube d} {K κ : ℝ} (hSG : CubeStatGood (openEdges a) V)
    (hG : envCubeSubaddGood h (envTranslation (-V.center) a) V.atOrigin K κ) :
    envCubeSubaddGood h a V K κ := by
  set a' := envTranslation (-V.center) a with ha'
  have hω : envTranslation V.center a' = a := envTranslation_envTranslation_neg V.center a
  have hO : openEdges (envTranslation V.center a') =
      configurationTranslation V.center (openEdges a') := rfl
  have hz : ∀ i, V.atOrigin.side ∣ V.center i := V.atOrigin_side_dvd_center
  have hz' : ∀ i, (3 : ℤ) ^ V.atOrigin.scale ∣ V.center i := hz
  have hLG' : CubeLocalGood (openEdges a') V.atOrigin := hSG.2
  have hLG : CubeLocalGood (configurationTranslation V.center (openEdges a'))
      (V.atOrigin.shift V.center) := by
    rw [← hO, hω, V.atOrigin_shift_center]
    exact hSG.1
  have hpart : ∀ x ∈ V.atOrigin.vertices,
      partitionCube (configurationTranslation V.center (openEdges a')) (x + V.center) =
        (partitionCube (openEdges a') x).shift V.center := by
    intro x hx
    rw [partitionCube_eq_cappedCube hLG ((TriadicCube.add_mem_shift_iff hz x).2 hx),
      partitionCube_eq_cappedCube hLG' hx]
    exact cappedCube_goodCubes_translation hz' (openEdges a') x
  obtain ⟨hP', hres', hμ, hν⟩ := hG
  have hres : PartitionResolved (openEdges a) V := by
    have := (partitionResolved_shift_iff hz hpart).2 hres'
    rwa [← hO, hω, V.atOrigin_shift_center] at this
  have hμe : ∀ q, envCubeMu a V q = envCubeMu a' V.atOrigin q := fun q => by
    have := envCubeMu_envTranslation_of_partition a' hres' hz hpart q
    rwa [hω, V.atOrigin_shift_center] at this
  have hνe : ∀ ξ, envCubeNu a V ξ = envCubeNu a' V.atOrigin ξ := fun ξ => by
    have := envCubeNu_envTranslation a' hz ξ
    rwa [hω, V.atOrigin_shift_center] at this
  have hsc : V.atOrigin.scale = V.scale := rfl
  refine ⟨hSG.1.1, hres, fun q => ?_, fun q => ?_⟩
  · rw [hμe q, ← hsc]
    exact hμ q
  · rw [hνe, ← hsc]
    exact hν q

/-- The environment law of a translated set. -/
theorem measure_preimage_envTranslation [NeZero d] (h : SourceAssumptions d lam P₀) (z : Vertex d)
    (s : Set (Environment d lam)) : (envP h) (envTranslation z ⁻¹' s) = (envP h) s :=
  (measurePreserving_envTranslation h.carried z).measure_preimage_emb
    (envTranslationMeasurableEquiv z).measurableEmbedding s

/-- A prescribed origin-cube tail transfers to translated environments and all cubes, with the
same exponent and the same subadditivity parameters, with conductances, uniformly in the law:
`c'` and `K''` are chosen before the law. -/
theorem exists_envCubeSubaddGood_tail_cube_of_origin_tail_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {K κ s c K' : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hc : 0 < c) (hK' : 0 ≤ K') :
    ∃ c' K'' : ℝ, 0 < c' ∧ 0 ≤ K'' ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob →
      (∀ m : ℕ, (envP h) {a | ¬ envCubeSubaddGood h a ⟨m, 0⟩ K κ} ≤
        ENNReal.ofReal (K' * Real.exp (-c * ((3 : ℝ) ^ m) ^ s))) →
      (∀ (m : ℕ) (z : Vertex d), (envP h)
        {a | ¬ envCubeSubaddGood h (envTranslation z a) ⟨m, 0⟩ K κ} ≤
          ENNReal.ofReal (K'' * Real.exp (-c' * ((3 : ℝ) ^ m) ^ s))) ∧
      ∀ V : TriadicCube d, (envP h) {a | ¬ envCubeSubaddGood h a V K κ} ≤
        ENNReal.ofReal (2 * K'' * Real.exp (-c' * ((3 : ℝ) ^ V.scale) ^ s)) := by
  obtain ⟨C₂, hC₂, c₂, hc₂, hgood⟩ :=
    exists_measure_not_envCubeStatGood_le_unif (lam := lam) hd hpc
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min c c₂ := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; exact lt_min hc hc₂
  have hc'c : c' ≤ c := by rw [hc']; exact min_le_left _ _
  have hc'c₂ : c' ≤ c₂ := by rw [hc']; exact min_le_right _ _
  obtain ⟨K'', hK''⟩ : ∃ K'' : ℝ, K'' = max K' (2 * C₂.toReal) := ⟨_, rfl⟩
  have hK''1 : K' ≤ K'' := by rw [hK'']; exact le_max_left _ _
  have hK''2 : 2 * C₂.toReal ≤ K'' := by rw [hK'']; exact le_max_right _ _
  refine ⟨c', K'', hc'0, hK'.trans hK''1, fun P₀ h hp htail => ⟨fun m z => ?_, fun V => ?_⟩⟩
  · have h1 := htail m
    rw [← measure_preimage_envTranslation h z] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hX : 0 ≤ ((3 : ℝ) ^ m) ^ s :=
      zero_le_one.trans (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hs0.le)
    refine mul_le_mul hK''1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hK'.trans hK''1)
    have := mul_le_mul_of_nonneg_right hc'c hX
    linarith
  · have hsub : {a | ¬ envCubeSubaddGood h a V K κ} ⊆ {a | ¬ CubeStatGood (openEdges a) V} ∪
        envTranslation (-V.center) ⁻¹' {a | ¬ envCubeSubaddGood h a ⟨V.scale, 0⟩ K κ} := by
      intro a ha
      by_contra hne
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_preimage, not_or, not_not] at hne
      exact ha (envCubeSubaddGood_of_statGood h hne.1 hne.2)
    have hX0 : 0 ≤ ((3 : ℝ) ^ V.scale) ^ s := by positivity
    have h1 : (envP h) {a | ¬ CubeStatGood (openEdges a) V} ≤
        ENNReal.ofReal (K'' * Real.exp (-c' * ((3 : ℝ) ^ V.scale) ^ s)) := by
      refine (hgood P₀ h hp V).trans ?_
      rw [show (2 : ℝ≥0∞) * C₂ = ENNReal.ofReal (2 * C₂.toReal) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hC₂, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul hK''2 (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (hK'.trans hK''1))
      have h3 : ((3 : ℝ) ^ V.scale) ^ s ≤ (3 : ℝ) ^ V.scale := by
        calc ((3 : ℝ) ^ V.scale) ^ s ≤ ((3 : ℝ) ^ V.scale) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hs1
          _ = _ := Real.rpow_one _
      have h4 := mul_le_mul_of_nonneg_right hc'c₂ hX0
      have h5 := mul_le_mul_of_nonneg_left h3 hc₂.le
      linarith
    have h2 : (envP h) (envTranslation (-V.center) ⁻¹'
          {a | ¬ envCubeSubaddGood h a ⟨V.scale, 0⟩ K κ}) ≤
        ENNReal.ofReal (K'' * Real.exp (-c' * ((3 : ℝ) ^ V.scale) ^ s)) := by
      rw [measure_preimage_envTranslation h]
      refine (htail V.scale).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul hK''1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hK'.trans hK''1)
      have := mul_le_mul_of_nonneg_right hc'c hX0
      linarith
    have hK''0 : 0 ≤ K'' * Real.exp (-c' * ((3 : ℝ) ^ V.scale) ^ s) :=
      mul_nonneg (hK'.trans hK''1) (Real.exp_pos _).le
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
    rw [← ENNReal.ofReal_add hK''0 hK''0]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith


/-- A prescribed origin-cube tail transfers to translated environments and all cubes, with the
same exponent and the same subadditivity parameters, with conductances. -/
theorem exists_envCubeSubaddGood_tail_cube_of_origin_tail [NeZero d]
    (h : SourceAssumptions d lam P₀) {K κ s c K' : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hc : 0 < c)
    (hK' : 0 ≤ K')
    (htail : ∀ m : ℕ, (envP h) {a | ¬ envCubeSubaddGood h a ⟨m, 0⟩ K κ} ≤
      ENNReal.ofReal (K' * Real.exp (-c * ((3 : ℝ) ^ m) ^ s))) :
    ∃ c' K'' : ℝ, 0 < c' ∧ 0 ≤ K'' ∧
      (∀ (m : ℕ) (z : Vertex d), (envP h)
        {a | ¬ envCubeSubaddGood h (envTranslation z a) ⟨m, 0⟩ K κ} ≤
          ENNReal.ofReal (K'' * Real.exp (-c' * ((3 : ℝ) ^ m) ^ s))) ∧
      ∀ V : TriadicCube d, (envP h) {a | ¬ envCubeSubaddGood h a V K κ} ≤
        ENNReal.ofReal (2 * K'' * Real.exp (-c' * ((3 : ℝ) ^ V.scale) ^ s)) := by
  obtain ⟨c', K'', hc', hK'', hN⟩ :=
    exists_envCubeSubaddGood_tail_cube_of_origin_tail_unif (lam := lam) h.two_le h.supercritical
      (K := K) (κ := κ) hs0 hs1 hc hK'
  exact ⟨c', K'', hc', hK'', hN P₀ h rfl htail⟩

/-- **Proposition 5.2 with conductances and stretched-exponential tails on every triadic cube,
uniformly in the law** (given the decay of Lemma 5.9). -/
theorem exists_envCubeSubaddGood_tail_cube_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K κ s c K' : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < s ∧ s ≤ 1 ∧ 0 < c ∧ 0 ≤ K' ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      (∀ (m : ℕ) (z : Vertex d), (envP h)
        {a | ¬ envCubeSubaddGood h (envTranslation z a) ⟨m, 0⟩ K κ} ≤
          ENNReal.ofReal (K' * Real.exp (-c * ((3 : ℝ) ^ m) ^ s))) ∧
      ∀ V : TriadicCube d, (envP h) {a | ¬ envCubeSubaddGood h a V K κ} ≤
        ENNReal.ofReal (2 * K' * Real.exp (-c * ((3 : ℝ) ^ V.scale) ^ s)) := by
  obtain ⟨K, κ, s, c, K', hK, hκ0, hκ1, hs0, hs1, hc, hK', htail⟩ :=
    exists_envCubeSubaddGood_tail_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨c', K'', hc', hK'', hcube⟩ :=
    exists_envCubeSubaddGood_tail_cube_of_origin_tail_unif (lam := lam) hd hpc (K := K)
      (κ := κ) hs0 hs1 hc hK'
  exact ⟨K, κ, s, c', K'', hK, hκ0, hκ1, hs0, hs1, hc', hK'', fun P₀ h hp h59 =>
    hcube P₀ h hp (htail P₀ h hp h59)⟩


/-- **Proposition 5.2 with conductances and stretched-exponential tails on every triadic cube**
(given the decay of Lemma 5.9). -/
theorem exists_envCubeSubaddGood_tail_cube_of_decay [NeZero d] (h : SourceAssumptions d lam P₀)
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K κ s c K' : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < s ∧ s ≤ 1 ∧ 0 < c ∧ 0 ≤ K' ∧
      (∀ (m : ℕ) (z : Vertex d), (envP h)
        {a | ¬ envCubeSubaddGood h (envTranslation z a) ⟨m, 0⟩ K κ} ≤
          ENNReal.ofReal (K' * Real.exp (-c * ((3 : ℝ) ^ m) ^ s))) ∧
      ∀ V : TriadicCube d, (envP h) {a | ¬ envCubeSubaddGood h a V K κ} ≤
        ENNReal.ofReal (2 * K' * Real.exp (-c * ((3 : ℝ) ^ V.scale) ^ s)) := by
  obtain ⟨K, κ, s, c, K', hK, hκ0, hκ1, hs0, hs1, hc, hK', hN⟩ :=
    exists_envCubeSubaddGood_tail_cube_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, κ, s, c, K', hK, hκ0, hκ1, hs0, hs1, hc, hK', hN P₀ h rfl h59⟩

end Rigidity.Conductance
