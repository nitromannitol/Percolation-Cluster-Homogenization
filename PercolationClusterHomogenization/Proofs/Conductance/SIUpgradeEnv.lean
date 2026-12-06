import PercolationClusterHomogenization.Proofs.Conductance.SIStepTwoEnv
import PercolationClusterHomogenization.Proofs.Conductance.RhoSubadditiveEnv
import PercolationClusterHomogenization.Proofs.Conductance.UniformMomentsEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSIUpgrade

/-!
# Lemma 5.11 of Armstrong and Dario with conductances, given the bound of Lemma 5.9: the tail of
`ρ(□_m)`

The weighted analogue of `Proofs/Cluster/GeneralSIUpgrade.lean`: Steps 1 and 3 of the proof of
Lemma 5.11, assembled with Step 2 (`measureReal_sum_min_envCubeRhoStat_gt_le_of_decay` of
`SIStepTwoEnv.lean`). For the cube `U = □_{n+3+j}` and its subcubes `V` of scale `n`, off three
events

* some partition cube of a vertex of `U` has scale larger than `ℓ` (probability at most
  `|U| · 2 exp(-a 3^{ℓ+3})`, `measure_not_envPartitionSizeLe_le`), which gives `ρ(V) ≤ C₁(ℓ)`
  (`envCubeRho_le_of_sizeLe`) and the subadditivity (5.56) with deterministic errors
  (`envCubeRho_le_avg_add_of_sizeLe`);
* some subcube is not in the good event of the stationary local versions (probability at most
  `3^{d(3+j)} · 2 C exp(-c 3ⁿ)`), so that `ρ(V) = ρ_stat(V) ∧ C₁` on every subcube
  (`envCubeRhoStat_eq_of_good`);
* the Chernoff event of Step 2 with the threshold `t = 2 (e - 1) (C + 1) (1 + C₁) rⁿ` (probability
  at most `27ᵈ exp(-3^{dj} rⁿ)`),

and then `ρ(U) ≤ t + C(ℓ) 3^{-n/2}` (`exists_envCubeRho_tail_of_decay`). The independence used in
Step 2 is derived from the product structure of the environment law (`RhoLocalEnv.lean`), not
assumed. The re-indexing of the subcubes (`sum_subcubesAt_eq_sum_sum_add_smul`) is conductance-free
and reused from the unit file.

λ changes: the cap `C₁(ℓ)` is `envCubeRhoCap = d S² d + λ⁻¹ d² K² 3^{2ℓ(d-1)} + 1` (unit:
`3^d/4 S² d + d² K² 3^{2ℓ(d-1)} + 1`), and the error constant is `envRhoSubaddConst`
(`3^d/2` for `ν`, `envMuSubaddConst`, see `RhoSubadditiveEnv.lean`). The constants `C`, `r` are
those of Step 2; everything else is as in the unit statement.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}

/-- The environment law of a source assumption. -/
local notation "envP " h:max => environmentLaw _ _ _ (SourceAssumptions.carried h)

/-- **The partition cubes of a cube are small with high probability** under the environment law,
uniformly in the law: the probability that some vertex of `U` has a partition cube of scale larger
than `ℓ` is at most `|U| · 2 exp(-a 3^{ℓ+3})`, with `a` chosen before the law. -/
theorem measure_not_envPartitionSizeLe_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (ℓ : ℕ),
      (envP h) {w | ¬ PartitionSizeLe (openEdges w) U ℓ} ≤
        ENNReal.ofReal (U.latticeVolume * (2 * Real.exp (-a * (3 : ℝ) ^ (ℓ + 3)))) := by
  obtain ⟨a, ha, hU⟩ := measure_not_partitionSizeLe_le hd hpc
  refine ⟨a, ha, fun P₀ h hp U ℓ => ?_⟩
  subst hp
  refine le_trans ?_ (hU U ℓ)
  calc (envP h) {w | ¬ PartitionSizeLe (openEdges w) U ℓ}
      ≤ (envP h).map openEdges {ω | ¬ PartitionSizeLe ω U ℓ} :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = _ := by rw [environmentLaw_map_openEdges h.carried]

/-- **The partition cubes of a cube are small with high probability** under the environment law:
the probability that some vertex of `U` has a partition cube of scale larger than `ℓ` is at most
`|U| · 2 exp(-a 3^{ℓ+3})`. -/
theorem measure_not_envPartitionSizeLe_le [NeZero d] (h : SourceAssumptions d lam P₀) :
    ∃ a : ℝ, 0 < a ∧ ∀ (U : TriadicCube d) (ℓ : ℕ),
      (envP h) {w | ¬ PartitionSizeLe (openEdges w) U ℓ} ≤
        ENNReal.ofReal (U.latticeVolume * (2 * Real.exp (-a * (3 : ℝ) ^ (ℓ + 3)))) := by
  obtain ⟨a, ha, hU⟩ := measure_not_envPartitionSizeLe_le_unif (lam := lam) h.two_le
    h.supercritical
  exact ⟨a, ha, fun U ℓ => hU P₀ h rfl U ℓ⟩

/-- The bound `C₁(ℓ)` of `ρ` on the subcubes, on the event of small partition cubes, plus one:
`d S² d + λ⁻¹ d² K² 3^{2ℓ(d-1)} + 1` (the unit bound has `3^d/4` in place of `d`, and no `λ⁻¹`). -/
noncomputable def envCubeRhoCap (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (S : ℝ) (ℓ : ℕ) : ℝ :=
  d * S ^ 2 * d +
    (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1))) + 1

/-- The cap for `ρ` is positive. -/
theorem envCubeRhoCap_pos (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (S : ℝ) (ℓ : ℕ) :
    0 < envCubeRhoCap d lam S ℓ := by
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
  unfold envCubeRhoCap
  positivity

/-- The deterministic assembly of the energy defect from the truncated local sums,
on the partition-size and local-agreement events. -/
theorem envCubeRho_le_of_cappedClassSum [NeZero d]
    (h : SourceAssumptions d lam P₀)
    {w : Environment d lam} {n j ℓ : ℕ} (hℓn : ℓ ≤ n) {S t : ℝ}
    (hSb : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|)
    (hSL : PartitionSizeLe (openEdges w) ⟨n + 3 + j, 0⟩ ℓ)
    (hSG : ∀ V ∈ (⟨n + 3 + j, 0⟩ : TriadicCube d).subcubesAt n, CubeStatGood (openEdges w) V)
    (hS : (∑ a ∈ (⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices,
      ∑ b ∈ (⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices,
        min (envCubeRhoStat h ⟨n, a + (27 : ℤ) • b⟩ w) (envCubeRhoCap d lam S ℓ)) ≤
      ((⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℝ) *
        ((⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices.card * t)) :
    envCubeRho h w ⟨n + 3 + j, 0⟩ ≤
      t + envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)) := by
  let U : TriadicCube d := ⟨n + 3 + j, 0⟩
  let A := (⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices
  let B := (⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices
  have hnU : n ≤ U.scale := show n ≤ n + 3 + j by omega
  have havg := envCubeRho_le_avg_add_of_sizeLe h hSL hℓn hnU hSb
  have hmin : ∀ V ∈ U.subcubesAt n,
      envCubeRho h w V = min (envCubeRhoStat h V w) (envCubeRhoCap d lam S ℓ) := by
    intro V hV
    rw [envCubeRhoStat_eq_of_good h (hSG V hV)]
    have hle := envCubeRho_le_of_sizeLe h hSL (TriadicCube.subset_of_mem_subcubesAt hnU hV)
      (by rw [TriadicCube.scale_of_mem_subcubesAt hV]; exact hℓn) hSb
    refine (min_eq_left (hle.trans ?_)).symm
    unfold envCubeRhoCap
    linarith
  have hsum : ∑ V ∈ U.subcubesAt n, envCubeRho h w V ≤ (A.card : ℝ) * ((B.card : ℝ) * t) := by
    rw [Finset.sum_congr rfl hmin]
    change (∑ V ∈ (⟨n + 3 + j, 0⟩ : TriadicCube d).subcubesAt n,
      min (envCubeRhoStat h V w) (envCubeRhoCap d lam S ℓ)) ≤ _
    rw [sum_subcubesAt_eq_sum_sum_add_smul]
    exact hS
  have hcardA : (A.card : ℝ) = 27 ^ d := by
    rw [TriadicCube.card_toIntegerCube_vertices]
    change ((3 : ℝ) ^ 3) ^ d = _
    norm_num
  have hcardB : (B.card : ℝ) = ((3 : ℝ) ^ j) ^ d := by
    rw [TriadicCube.card_toIntegerCube_vertices]
    rfl
  have hcardU : ((U.subcubesAt n).card : ℝ) = ((3 : ℝ) ^ (3 + j)) ^ d := by
    rw [card_subcubesAt_eq_general hnU, Rigidity.Proofs.Multiscale.card_centers hnU,
      show U.scale - n = 3 + j by dsimp [U]; omega]
    push_cast
    rfl
  have hcnt : ((U.subcubesAt n).card : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
    rw [hcardU, hcardA, hcardB, ← mul_pow, pow_add]
    norm_num
  have hpos : (0 : ℝ) < (U.subcubesAt n).card := by rw [hcardU]; positivity
  have havg' : ((U.subcubesAt n).card : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n, envCubeRho h w V ≤ t := by
    rw [inv_mul_le_iff₀ hpos, hcnt]
    linarith
  exact havg.trans (by linarith only [havg'])

/-- **Lemma 5.11 of Armstrong and Dario, uniformly in the law** (every dimension `d ≥ 2`, given the
bound of Lemma 5.9, in the form of a tail bound): the constants `C, r, a, C₂, c` are chosen before
the law. -/
theorem exists_envCubeRho_tail_of_decay_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧ ∃ a : ℝ, 0 < a ∧ ∃ C₂ : ℝ≥0∞, C₂ ≠ ∞ ∧ ∃ c : ℝ,
      0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ {S : ℝ},
      (∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) →
      ∀ n j ℓ : ℕ, ℓ ≤ n →
        (envP h) {w | ¬ (PartitionSizeLe (openEdges w) ⟨n + 3 + j, 0⟩ ℓ ∧
            envCubeRho h w ⟨n + 3 + j, 0⟩ ≤
              2 * (Real.exp 1 - 1) * (C + 1) * (1 + envCubeRhoCap d lam S ℓ) * r ^ n +
                envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)))} ≤
          ENNReal.ofReal (((3 : ℝ) ^ (n + 3 + j)) ^ d * (2 * Real.exp (-a * (3 : ℝ) ^ (ℓ + 3)))) +
            ENNReal.ofReal (((3 : ℝ) ^ (3 + j)) ^ d) *
              (2 * C₂ * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n))) +
            ENNReal.ofReal ((27 : ℝ) ^ d * Real.exp (-(((3 : ℝ) ^ j) ^ d * r ^ n))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, r, hC, hr13, hr1, hstep⟩ :=
    measureReal_sum_min_envCubeRhoStat_gt_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1
      (N₉ := N₉)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr13
  obtain ⟨a, ha, hreach⟩ := measure_not_envPartitionSizeLe_le_unif (lam := lam) hd hpc
  obtain ⟨C₂, hC₂, c, hc, hgood⟩ := exists_measure_not_envCubeStatGood_le_unif (lam := lam) hd hpc
  refine ⟨C, r, hC, hr13, hr1, a, ha, C₂, hC₂, c, hc,
    fun P₀ h hp h59 {S} hSb n j ℓ hℓn => ?_⟩
  set μ := envP h with hμ
  set U : TriadicCube d := ⟨n + 3 + j, 0⟩ with hU
  have hnU : n ≤ U.scale := show n ≤ n + 3 + j by omega
  set A := (⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices with hA
  set B := (⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices with hB
  have hAc : (A.card : ℝ) = 27 ^ d := by
    rw [hA, TriadicCube.card_toIntegerCube_vertices]
    change ((3 : ℝ) ^ 3) ^ d = _
    norm_num
  have hBc : (B.card : ℝ) = ((3 : ℝ) ^ j) ^ d := by
    rw [hB, TriadicCube.card_toIntegerCube_vertices]
    rfl
  have hsubc : ((U.subcubesAt n).card : ℝ) = ((3 : ℝ) ^ (3 + j)) ^ d := by
    rw [hU, card_subcubesAt_eq_general (show n ≤ n + 3 + j by omega),
      Rigidity.Proofs.Multiscale.card_centers (show n ≤ n + 3 + j by omega),
      show n + 3 + j - n = 3 + j by omega]
    push_cast
    rfl
  set C₁ := envCubeRhoCap d lam S ℓ with hC₁
  have hC₁0 : 0 < C₁ := envCubeRhoCap_pos d lam S ℓ
  set t : ℝ := 2 * (Real.exp 1 - 1) * (C + 1) * (1 + C₁) * r ^ n with ht
  set E₁ := {w : Environment d lam | ¬ PartitionSizeLe (openEdges w) U ℓ} with hE₁
  set E₂ := ⋃ V ∈ U.subcubesAt n, {w : Environment d lam | ¬ CubeStatGood (openEdges w) V} with hE₂
  set E₃ := {w : Environment d lam | (A.card : ℝ) * ((B.card : ℝ) * t) <
    ∑ a ∈ A, ∑ b ∈ B, min (envCubeRhoStat h ⟨n, a + (27 : ℤ) • b⟩ w) C₁} with hE₃
  have hsub : {w | ¬ (PartitionSizeLe (openEdges w) U ℓ ∧ envCubeRho h w U ≤
      t + envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)))} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro w hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have hSL : PartitionSizeLe (openEdges w) U ℓ := not_not.1 h1
    have hSG : ∀ V ∈ U.subcubesAt n, CubeStatGood (openEdges w) V := fun V hV => by
      by_contra hV'
      exact h2 (Set.mem_iUnion₂.2 ⟨V, hV, hV'⟩)
    have hS3 : ∑ a ∈ A, ∑ b ∈ B, min (envCubeRhoStat h ⟨n, a + (27 : ℤ) • b⟩ w) C₁ ≤
        (A.card : ℝ) * ((B.card : ℝ) * t) := not_lt.1 h3
    apply hω
    refine ⟨hSL, ?_⟩
    exact envCubeRho_le_of_cappedClassSum h hℓn hSb hSL hSG hS3
  have hP₁ : μ E₁ ≤ ENNReal.ofReal (((3 : ℝ) ^ (n + 3 + j)) ^ d *
      (2 * Real.exp (-a * (3 : ℝ) ^ (ℓ + 3)))) :=
    hreach P₀ h hp U ℓ
  have hP₂ : μ E₂ ≤ ENNReal.ofReal (((3 : ℝ) ^ (3 + j)) ^ d) *
      (2 * C₂ * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ V ∈ U.subcubesAt n, μ {w | ¬ CubeStatGood (openEdges w) V}
        ≤ ∑ _V ∈ U.subcubesAt n, 2 * C₂ * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n)) :=
          Finset.sum_le_sum fun V hV => (hgood P₀ h hp V).trans
            (by rw [TriadicCube.scale_of_mem_subcubesAt hV])
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hsubc]
  have hP₃ : μ E₃ ≤ ENNReal.ofReal ((27 : ℝ) ^ d * Real.exp (-(((3 : ℝ) ^ j) ^ d * r ^ n))) := by
    have h := hstep P₀ h hp h59 n j hC₁0 t
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E₃)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    rw [hAc, hBc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have he : 1 ≤ Real.exp 1 - 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have hrn : 0 < r ^ n := pow_pos hr0 n
    have hkey : C₁ * r ^ n ≤ t - (Real.exp 1 - 1) * (C * (1 + C₁) * r ^ n) := by
      rw [ht]
      have h1 : C₁ * r ^ n ≤ (1 + C₁) * r ^ n := by nlinarith
      have h2 : 1 ≤ (Real.exp 1 - 1) * (C + 2) := by nlinarith
      have h3 : (1 + C₁) * r ^ n ≤ (Real.exp 1 - 1) * (C + 2) * ((1 + C₁) * r ^ n) := by
        have : 0 ≤ (1 + C₁) * r ^ n := by positivity
        nlinarith
      nlinarith
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hC₁0]
    have h9 : (0 : ℝ) ≤ ((3 : ℝ) ^ j) ^ d := by positivity
    have := mul_le_mul_of_nonneg_left hkey h9
    nlinarith
  calc μ {w | ¬ (PartitionSizeLe (openEdges w) U ℓ ∧ envCubeRho h w U ≤
        t + envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)))}
      ≤ μ (E₁ ∪ E₂ ∪ E₃) := measure_mono hsub
    _ ≤ μ E₁ + μ E₂ + μ E₃ := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hP₁ hP₂) hP₃

/-- **Lemma 5.11 of Armstrong and Dario** (every dimension `d ≥ 2`, given the bound of Lemma 5.9,
in the form of a tail bound): for `ℓ ≤ n`, off an event of probability at most
`|□_{n+3+j}| 2 exp(-a 3^{ℓ+3}) + 3^{d(3+j)} 2 C₂ exp(-c 3ⁿ) + 27ᵈ exp(-3^{dj} rⁿ)`, the partition
cubes of the vertices of `□_{n+3+j}` have scale at most `ℓ` and
`ρ(□_{n+3+j}) ≤ 2 (e - 1) (C + 1) (1 + C₁(ℓ)) rⁿ + C(ℓ) 3^{-n/2}`. -/
theorem exists_envCubeRho_tail_of_decay [NeZero d] (h : SourceAssumptions d lam P₀)
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ C r : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧ ∃ a : ℝ, 0 < a ∧ ∃ C₂ : ℝ≥0∞, C₂ ≠ ∞ ∧ ∃ c : ℝ,
      0 < c ∧
      ∀ {S : ℝ},
      (∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) →
      ∀ n j ℓ : ℕ, ℓ ≤ n →
        (envP h) {w | ¬ (PartitionSizeLe (openEdges w) ⟨n + 3 + j, 0⟩ ℓ ∧
            envCubeRho h w ⟨n + 3 + j, 0⟩ ≤
              2 * (Real.exp 1 - 1) * (C + 1) * (1 + envCubeRhoCap d lam S ℓ) * r ^ n +
                envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)))} ≤
          ENNReal.ofReal (((3 : ℝ) ^ (n + 3 + j)) ^ d * (2 * Real.exp (-a * (3 : ℝ) ^ (ℓ + 3)))) +
            ENNReal.ofReal (((3 : ℝ) ^ (3 + j)) ^ d) *
              (2 * C₂ * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n))) +
            ENNReal.ofReal ((27 : ℝ) ^ d * Real.exp (-(((3 : ℝ) ^ j) ^ d * r ^ n))) := by
  obtain ⟨C, r, hC, hr13, hr1, a, ha, C₂, hC₂, c, hc, hN⟩ :=
    exists_envCubeRho_tail_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨C, r, hC, hr13, hr1, a, ha, C₂, hC₂, c, hc, fun {S} hSb n j ℓ hℓn =>
    hN P₀ h rfl h59 hSb n j ℓ hℓn⟩

end Rigidity.Conductance
