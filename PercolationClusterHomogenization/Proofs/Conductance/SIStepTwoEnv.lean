import PercolationClusterHomogenization.Proofs.Conductance.OmegaSupRateTailEnv
import PercolationClusterHomogenization.Proofs.Conductance.RhoLocalEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLocalization
import PercolationClusterHomogenization.Proofs.Conductance.UniformMomentsEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSIStepTwo

/-!
# Step 2 of the proof of Lemma 5.11 of Armstrong and Dario with conductances, given the bound of
Lemma 5.9

The weighted analogue of `Proofs/Cluster/GeneralSIStepTwo.lean`: for the subcubes `z + □_n` of a
large cube, the average of the truncated stationary local versions
`ρ_stat(z + □_n) ∧ C₁` (`envCubeRhoStat`) exceeds `t` with small probability. The mean bound
`E[ρ_stat(□_n) ∧ C₁] ≤ C (1 + C₁) rⁿ` (`exists_integral_min_envCubeRhoStat_le_of_decay`) follows
from the majorant of `ρ(□_n)` (`exists_envCubeRho_majorant_of_decay`, given the bound of Lemma 5.9)
and the localization of the partition (`exists_measure_not_envCubeLocalGood_le`). The
independence of the local versions on the groups `⟨n, a + 27 b⟩` of cubes with pairwise disjoint
local regions is derived from `indepFun_comp_envCubeRhoStat_sum` (itself derived from the product
structure of the environment law, `RhoLocalEnv.lean`) and `disjoint_localRegion_add_smul` of the
unit file, which is conductance-free and reused. The Chernoff bound is the generic
`Rigidity.Proofs.Cluster.measureReal_sum_ge_le_of_bounded`, applied with the environment law, and
a union bound over the `27ᵈ` groups gives
`measureReal_sum_min_envCubeRhoStat_gt_le_of_decay`.

λ changes: none beyond those inside the inputs (the majorant constant of `OmegaSupRateTailEnv`);
the constants `C`, `r` here are those of the inputs.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical Matrix ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}

/-- The environment law of a source assumption. -/
local notation "envP " h:max => environmentLaw _ _ _ (SourceAssumptions.carried h)

/-- Translation by `0` is the identity. -/
theorem envTranslation_zero (a : Environment d lam) : envTranslation 0 a = a := by
  funext e
  change a (bondTranslation (-0) e) = a e
  rw [neg_zero, bondTranslation_zero]

/-- At the cube at the origin, the stationary version of `ρ` is the local version. -/
theorem envCubeRhoStat_atOrigin [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d)
    (a : Environment d lam) :
    envCubeRhoStat h V.atOrigin a = envCubeRhoLoc h V.atOrigin a := by
  have hc : V.atOrigin.center = 0 := funext fun i => by
    simp [TriadicCube.center, TriadicCube.atOrigin]
  unfold envCubeRhoStat
  rw [hc, neg_zero, envTranslation_zero]
  rfl

/-- The localization failure, uniformly in the law: the constants are chosen before `P₀`. -/
theorem exists_measure_not_envCubeLocalGood_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ V : TriadicCube d,
      environmentLaw d lam P₀ h.carried {a | ¬ CubeLocalGood (openEdges a) V} ≤
        C * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, hbad⟩ := exists_measure_not_cubeLocalGood_le hd hpc
  refine ⟨C, hC, c, hc, fun P₀ h hp V => ?_⟩
  subst hp
  refine le_trans ?_ (hbad V)
  calc environmentLaw d lam P₀ h.carried {a | ¬ CubeLocalGood (openEdges a) V}
      ≤ (environmentLaw d lam P₀ h.carried).map openEdges {ω | ¬ CubeLocalGood ω V} :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = _ := by rw [environmentLaw_map_openEdges h.carried]

/-- The mean of the truncated stationary energy defect is bounded by the geometric mean error
in (5.42) plus the truncation level times the localization failure probability, uniformly in the
law. -/
theorem exists_integral_min_envCubeRhoStat_le_mean_add_localization_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ C r A a : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧ 0 ≤ A ∧ 0 < a ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ (V : TriadicCube d) {C₁ : ℝ}, 0 ≤ C₁ →
        ∫ w, min (envCubeRhoStat h V w) C₁ ∂(envP h) ≤
          C * r ^ V.scale + A * Real.exp (-a * (3 : ℝ) ^ V.scale) * C₁ := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, r₀, hC, hr₀0, hr₀1, hM⟩ :=
    exists_envCubeRho_majorant_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨Cg, hCg, c, hc, hloc⟩ := exists_measure_not_envCubeLocalGood_le_unif (lam := lam) hd hpc
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = max r₀ (1 / 3) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_max_of_lt_left hr₀0
  have hr13 : 1 / 3 ≤ r := by rw [hr]; exact le_max_right _ _
  have hr1 : r < 1 := by rw [hr]; exact max_lt hr₀1 (by norm_num)
  refine ⟨C, r, Cg.toReal, c, hC, hr13, hr1, ENNReal.toReal_nonneg, hc,
    fun P₀ h hp h59 V C₁ hC₁ => ?_⟩
  set μ := envP h with hμ
  set n := V.scale with hn
  have hg : Continuous fun y : ℝ => min y C₁ := continuous_id.min continuous_const
  have hmap := map_envCubeRhoStat_shift h (V := V.atOrigin) (z := V.center)
    V.atOrigin_side_dvd_center
  rw [V.atOrigin_shift_center] at hmap
  have e1 : ∫ w, min (envCubeRhoStat h V w) C₁ ∂μ =
      ∫ y, min y C₁ ∂(μ.map (envCubeRhoStat h V)) :=
    (integral_map (measurable_envCubeRhoStat h V).aemeasurable hg.aestronglyMeasurable).symm
  have e2 : ∫ w, min (envCubeRhoStat h V.atOrigin w) C₁ ∂μ =
      ∫ y, min y C₁ ∂(μ.map (envCubeRhoStat h V.atOrigin)) :=
    (integral_map (measurable_envCubeRhoStat h _).aemeasurable hg.aestronglyMeasurable).symm
  rw [e1, hmap, ← e2]
  simp only [envCubeRhoStat_atOrigin]
  set W : TriadicCube d := V.atOrigin with hW
  obtain ⟨Φ, hΦi, hΦle, hΦint⟩ := hM P₀ h hp h59 n
  set Bad : Set (Environment d lam) := {w | ¬ CubeLocalGood (openEdges w) W} with hBad
  have hpt : ∀ᵐ w ∂μ, min (envCubeRhoLoc h W w) C₁ ≤
      Φ w + Bad.indicator (fun _ => C₁) w := by
    filter_upwards [hΦle] with w hω
    by_cases hgood : CubeLocalGood (openEdges w) W
    · have h0 : Bad.indicator (fun _ => C₁) w = 0 := by
        simp [hBad, hgood]
      rw [h0, add_zero]
      refine (min_le_left _ _).trans ?_
      rw [envCubeRhoLoc_eq_of_good h hgood]
      exact hω
    · have h1 : Bad.indicator (fun _ => C₁) w = C₁ := by
        simp [hBad, hgood]
      rw [h1]
      have hΦ0 : 0 ≤ Φ w := (envCubeRho_nonneg h _ _).trans hω
      linarith [min_le_right (envCubeRhoLoc h W w) C₁]
  have hS : MeasurableSet Bad := (measurable_openEdges (measurableSet_cubeLocalGood W)).compl
  have hind : Integrable (Bad.indicator (fun _ => C₁)) μ :=
    (integrable_const C₁).indicator hS
  have hmin_i : Integrable (fun w => min (envCubeRhoLoc h W w) C₁) μ :=
    (integrable_const C₁).mono'
      ((measurable_envCubeRhoLoc h W).min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (envCubeRhoLoc_nonneg h W w) hC₁)]
        exact min_le_right _ _)
  have hsum_i : Integrable (fun w => Φ w + Bad.indicator (fun _ => C₁) w) μ := hΦi.add hind
  have h1 := integral_mono_ae hmin_i hsum_i hpt
  rw [integral_add hΦi hind, integral_indicator_const _ hS,
    smul_eq_mul] at h1
  have hP : μ.real Bad ≤ Cg.toReal * Real.exp (-c * (3 : ℝ) ^ n) := by
    have h := hloc P₀ h hp W
    have hfin : Cg * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ W.scale)) ≠ ∞ := by finiteness
    calc μ.real Bad = (μ Bad).toReal := rfl
      _ ≤ (Cg * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ W.scale))).toReal :=
          ENNReal.toReal_mono hfin h
      _ = Cg.toReal * Real.exp (-c * (3 : ℝ) ^ n) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
          rfl
  have hrr : r₀ ^ n ≤ r ^ n := pow_le_pow_left₀ hr₀0.le (by rw [hr]; exact le_max_left _ _) n
  have hmean : ∫ w, Φ w ∂μ ≤ C * r ^ n := hΦint.trans (mul_le_mul_of_nonneg_left hrr hC)
  exact h1.trans (add_le_add hmean (mul_le_mul_of_nonneg_right hP hC₁))

/-- The mean of the truncated stationary energy defect is bounded by the geometric mean error
in (5.42) plus the truncation level times the localization failure probability. -/
theorem exists_integral_min_envCubeRhoStat_le_mean_add_localization [NeZero d]
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ C r A a : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧ 0 ≤ A ∧ 0 < a ∧
      ∀ (V : TriadicCube d) {C₁ : ℝ}, 0 ≤ C₁ →
        ∫ w, min (envCubeRhoStat h V w) C₁ ∂(envP h) ≤
          C * r ^ V.scale + A * Real.exp (-a * (3 : ℝ) ^ V.scale) * C₁ := by
  obtain ⟨C, r, A, a, hC, hr13, hr1, hA, ha, hN⟩ :=
    exists_integral_min_envCubeRhoStat_le_mean_add_localization_unif (lam := lam) h.two_le
      h.supercritical hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨C, r, A, a, hC, hr13, hr1, hA, ha, fun V C₁ hC₁ => hN P₀ h rfl h59 V hC₁⟩

/-- A geometric bound for the mean of the truncated stationary local energy defect, uniformly in
the law. -/
theorem exists_integral_min_envCubeRhoStat_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ (V : TriadicCube d) {C₁ : ℝ}, 0 ≤ C₁ →
      ∫ w, min (envCubeRhoStat h V w) C₁ ∂(envP h) ≤ C * (1 + C₁) * r ^ V.scale := by
  obtain ⟨C, r, A, a, hC, hr13, hr1, hA, ha, hmean⟩ :=
    exists_integral_min_envCubeRhoStat_le_mean_add_localization_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉
      hρ₉1 (N₉ := N₉)
  refine ⟨C + A * a⁻¹, r, by positivity, hr13, hr1, fun P₀ h hp h59 V C₁ hC₁ =>
    (hmean P₀ h hp h59 V hC₁).trans ?_⟩
  have he := exp_neg_mul_three_pow_le_inv_mul_pow (r := r) ha hr13 V.scale
  have hA₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hA) hC₁
  have hrn : 0 ≤ r ^ V.scale := pow_nonneg (by linarith) _
  have hainv : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
  nlinarith [mul_nonneg (mul_nonneg hC hC₁) hrn, mul_nonneg (mul_nonneg hA hainv) hrn]

/-- A geometric bound for the mean of the truncated stationary local energy defect. -/
theorem exists_integral_min_envCubeRhoStat_le_of_decay [NeZero d]
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ C r : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧ ∀ (V : TriadicCube d) {C₁ : ℝ}, 0 ≤ C₁ →
      ∫ w, min (envCubeRhoStat h V w) C₁ ∂(envP h) ≤ C * (1 + C₁) * r ^ V.scale := by
  obtain ⟨C, r, hC, hr13, hr1, hN⟩ :=
    exists_integral_min_envCubeRhoStat_le_of_decay_unif (lam := lam) h.two_le
      h.supercritical hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨C, r, hC, hr13, hr1, fun V C₁ hC₁ => hN P₀ h rfl h59 V hC₁⟩

/-- **Step 2 of the proof of Lemma 5.11 of Armstrong and Dario, uniformly in the law** (every
dimension `d ≥ 2`, given the bound of Lemma 5.9): `C`, `r` are chosen before the law. -/
theorem measureReal_sum_min_envCubeRhoStat_gt_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ (n j : ℕ) {C₁ : ℝ}, 0 < C₁ → ∀ t : ℝ,
      (envP h).real {w |
        ((⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℝ) *
          ((⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices.card * t) <
        ∑ a ∈ (⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices,
          ∑ b ∈ (⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices,
            min (envCubeRhoStat h ⟨n, a + (27 : ℤ) • b⟩ w) C₁} ≤
        ((⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℝ) *
          Real.exp (-(((⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℝ) *
            (t - (Real.exp 1 - 1) * (C * (1 + C₁) * r ^ n))) / C₁) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, r, hC, hr13, hr1, hE⟩ :=
    exists_integral_min_envCubeRhoStat_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1
      (N₉ := N₉)
  refine ⟨C, r, hC, hr13, hr1, fun P₀ h hp h59 n j C₁ hC₁ t => ?_⟩
  set A := (⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices with hA
  set B := (⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices with hB
  set X : Vertex d → Vertex d → Environment d lam → ℝ := fun a b w =>
    min (envCubeRhoStat h ⟨n, a + (27 : ℤ) • b⟩ w) C₁ with hX
  have hg : Measurable fun y : ℝ => min y C₁ := measurable_id.min measurable_const
  have hgroup : ∀ a ∈ A, (envP h).real {w | (B.card : ℝ) * t ≤ ∑ b ∈ B, X a b w} ≤
      Real.exp (-((B.card : ℝ) * (t - (Real.exp 1 - 1) * (C * (1 + C₁) * r ^ n))) / C₁) := by
    intro a _
    refine Rigidity.Proofs.Cluster.measureReal_sum_ge_le_of_bounded B (X a)
      (fun b => (measurable_envCubeRhoStat h _).min measurable_const) hC₁
      (fun b w => le_min (envCubeRhoStat_nonneg h _ w) hC₁.le) (fun b w => min_le_right _ _)
      (fun b _ => hE P₀ h hp h59 ⟨n, a + (27 : ℤ) • b⟩ hC₁.le) (fun b hb T hT hbT => ?_) t
    exact indepFun_comp_envCubeRhoStat_sum h (fun b => (⟨n, a + (27 : ℤ) • b⟩ : TriadicCube d)) hg
      (fun b _ b' _ hbb => disjoint_localRegion_add_smul n a hbb) hb hT hbT
  have hsub : {w | (A.card : ℝ) * ((B.card : ℝ) * t) < ∑ a ∈ A, ∑ b ∈ B, X a b w} ⊆
      ⋃ a ∈ A, {w | (B.card : ℝ) * t ≤ ∑ b ∈ B, X a b w} := by
    intro w hω
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hne
    have : ∑ a ∈ A, ∑ b ∈ B, X a b w ≤ ∑ _a ∈ A, (B.card : ℝ) * t :=
      Finset.sum_le_sum fun a ha => (hne a ha).le
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact absurd hω (not_lt.2 this)
  calc (envP h).real
        {w | (A.card : ℝ) * ((B.card : ℝ) * t) < ∑ a ∈ A, ∑ b ∈ B, X a b w}
      ≤ (envP h).real (⋃ a ∈ A, {w | (B.card : ℝ) * t ≤ ∑ b ∈ B, X a b w}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ a ∈ A, (envP h).real {w | (B.card : ℝ) * t ≤ ∑ b ∈ B, X a b w} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ A, Real.exp (-((B.card : ℝ) *
          (t - (Real.exp 1 - 1) * (C * (1 + C₁) * r ^ n))) / C₁) :=
        Finset.sum_le_sum hgroup
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Step 2 of the proof of Lemma 5.11 of Armstrong and Dario** (every dimension `d ≥ 2`, given
the bound of Lemma 5.9): with `A` the indices of the cube of scale `3` and `B` those of the cube
of scale `j` at the origin,
`P[∑_{a ∈ A} ∑_{b ∈ B} ρ_stat(⟨n, a + 27 b⟩) ∧ C₁ > |A| |B| t]
  ≤ |A| exp(-|B| (t - (e - 1) C (1 + C₁) rⁿ) / C₁)`. -/
theorem measureReal_sum_min_envCubeRhoStat_gt_le_of_decay [NeZero d]
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ C r : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧ ∀ (n j : ℕ) {C₁ : ℝ}, 0 < C₁ → ∀ t : ℝ,
      (envP h).real {w |
        ((⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℝ) *
          ((⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices.card * t) <
        ∑ a ∈ (⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices,
          ∑ b ∈ (⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices,
            min (envCubeRhoStat h ⟨n, a + (27 : ℤ) • b⟩ w) C₁} ≤
        ((⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℝ) *
          Real.exp (-(((⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℝ) *
            (t - (Real.exp 1 - 1) * (C * (1 + C₁) * r ^ n))) / C₁) := by
  obtain ⟨C, r, hC, hr13, hr1, hN⟩ :=
    measureReal_sum_min_envCubeRhoStat_gt_le_of_decay_unif (lam := lam) h.two_le
      h.supercritical hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨C, r, hC, hr13, hr1, fun n j C₁ hC₁ t => hN P₀ h rfl h59 n j hC₁ t⟩

end Rigidity.Conductance
