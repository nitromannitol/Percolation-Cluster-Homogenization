import PercolationClusterHomogenization.Proofs.Conductance.SubaddCubeEnv
import PercolationClusterHomogenization.Proofs.Conductance.IsOsEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralBoundN

/-!
# Proposition 5.13 of Armstrong and Dario with conductances

The weighted version of `exists_cubeBoundN_general_of_decay`
(`Proofs/Cluster/GeneralBoundN.lean`), in the `_of_decay` form (all constants explicit inputs).
For a mesoscopic scale `nf m ≤ m ≤ L nf m`, the bad event at scale `m` (some subcube of scale
`nf m` of `□_m`, or some translate `z + □_{nf m}`, `z ∈ □_m`, fails `envCubeSubaddGood`) has
probability at most `3 K' K₁ exp(-(c/2) (3^m)^{s/L})` under the environment law, by the tails of
`exists_envCubeSubaddGood_tail_cube_of_decay` and the translation invariance of the law; the random
scale `𝒩 = 3 sup {3^m : bad at m}` (Definition 5.12) is `O_{s/L}(θ)` for the law of the environment
(`IsOs`) by the exceptional-scale moment bound `exceptionalScale_exp_moment`. The probabilistic
lemmas (`exists_three_pow_mul_exp_rpow_le`, `mem_subcubesAt_of_subset_general`,
`exceptionalScale_exp_moment`) do not involve the conductances and are used as they are. The
conductances enter only through `K`, `κ`, `s`, `c`, `K'` of the tails: `K`, `κ` are those of
`exists_envCubeSubaddGood_tail_of_decay`, and the exponent is `s / L`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}

/-- The environment law of a source assumption. -/
local notation "envP " h:max => environmentLaw _ _ _ (SourceAssumptions.carried h)

/-- The exponential moment of a scale with values in `[0, ∞]` is the bound `O_s` of its real
part, for a probability measure. -/
theorem isOs_toReal_of_exp_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → ℝ≥0∞} {s θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω => Real.exp (((M ω).toReal / θ) ^ s)) μ)
    (hle : (∫ ω, Real.exp (((M ω).toReal / θ) ^ s) ∂μ) ≤ 2) :
    IsOs μ (fun ω => (M ω).toReal) s θ := by
  have e : ∀ ω, Real.exp (Real.rpow (max ((M ω).toReal / θ) 0) s) =
      Real.exp (((M ω).toReal / θ) ^ s) := fun ω => by
    rw [max_eq_left (div_nonneg ENNReal.toReal_nonneg hθ.le)]
    rfl
  unfold IsOs
  simp only [e]
  exact ⟨hint, hle⟩

/-- A prescribed origin-cube tail yields a common mesoscopic scale with exponent `s / L`, for the
law of the environment, uniformly in the law: `θ` is chosen before the law. -/
theorem exists_envCubeBoundN_general_of_tail_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ))
    {K κ s c₀ K₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K₀)
    {L : ℕ} (hL : 0 < L) (nf : ℕ → ℕ) (hnf : ∀ m, nf m ≤ m ∧ m ≤ L * nf m) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob →
      (∀ m : ℕ, (envP h) {a | ¬ envCubeSubaddGood h a ⟨m, 0⟩ K κ} ≤
        ENNReal.ofReal (K₀ * Real.exp (-c₀ * ((3 : ℝ) ^ m) ^ s))) →
      ∃ N : Environment d lam → ℝ,
      Measurable N ∧ (∀ a, 0 ≤ N a) ∧ IsOs (envP h) N (s / L) θ ∧
        ∀ᵐ a ∂(envP h), ∀ m : ℕ, N a ≤ 3 ^ m →
          (∀ V : TriadicCube d, V.scale = nf m →
            V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
          ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            envCubeSubaddGood h (envTranslation (-z) a) ⟨nf m, 0⟩ K κ := by
  obtain ⟨c, K', hc, hK', hcubeu⟩ :=
    exists_envCubeSubaddGood_tail_cube_of_origin_tail_unif (lam := lam) hd hpc (K := K) (κ := κ)
      hs0 hs1 hc₀ hK₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs'0 : 0 < s / L := by positivity
  obtain ⟨K₁, hK₁0, h₁⟩ := exists_three_pow_mul_exp_rpow_le (d := d) hc hs'0
  obtain ⟨θ, hθ, hθmom⟩ := uniform_exceptionalScale_exp_moment (Ω := Environment d lam)
    (ENNReal.ofReal (3 * K' * K₁)) ENNReal.ofReal_ne_top (s / L) (c / 2) hs'0 (by positivity)
  refine ⟨3 * θ, by positivity, fun P₀ h hp htail => ?_⟩
  obtain ⟨htr, hcube⟩ := hcubeu P₀ h hp htail
  set μ := envP h with hμ
  obtain ⟨bad, hbad⟩ : ∃ bad : ℕ → Set (Environment d lam), ∀ m, bad m = {a |
      ¬ ((∀ V : TriadicCube d, V.scale = nf m →
          V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
        ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
          envCubeSubaddGood h (envTranslation (-z) a) ⟨nf m, 0⟩ K κ)} :=
    ⟨_, fun _ => rfl⟩
  have hsumle : ∀ {ι : Type} (S : Finset ι) (f : ι → ℝ≥0∞) {b : ℝ},
      (∀ i ∈ S, f i ≤ ENNReal.ofReal b) → ∑ i ∈ S, f i ≤ ENNReal.ofReal (S.card * b) := by
    intro ι S f b h
    by_cases hb : 0 ≤ b
    · refine (Finset.sum_le_card_nsmul S f _ h).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · have h0 : ∀ i ∈ S, f i = 0 := fun i hi => by
        have := h i hi
        rwa [ENNReal.ofReal_of_nonpos (not_le.1 hb).le, nonpos_iff_eq_zero] at this
      rw [Finset.sum_eq_zero h0]
      exact zero_le
  have hbadm : ∀ m, μ (bad m) ≤ ENNReal.ofReal (3 * K' * K₁) *
      ENNReal.ofReal (Real.exp (-(c / 2) * ((3 : ℝ) ^ m) ^ (s / L))) := by
    intro m
    rw [hbad]
    have hnm : nf m ≤ (⟨m, 0⟩ : TriadicCube d).scale := (hnf m).1
    have hLn : (m : ℝ) ≤ L * (nf m : ℝ) := by exact_mod_cast (hnf m).2
    generalize nf m = n at hnm hLn ⊢
    have hsub : {a | ¬ ((∀ V : TriadicCube d, V.scale = n →
          V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
        ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
          envCubeSubaddGood h (envTranslation (-z) a) ⟨n, 0⟩ K κ)} ⊆
        (⋃ V ∈ (⟨m, 0⟩ : TriadicCube d).subcubesAt n,
          {a | ¬ envCubeSubaddGood h a V K κ}) ∪
        ⋃ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
          {a | ¬ envCubeSubaddGood h (envTranslation (-z) a) ⟨n, 0⟩ K κ} := by
      intro a ha
      simp only [Set.mem_setOf_eq] at ha
      by_contra hne
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
        not_not] at hne
      apply ha
      refine ⟨fun V hV hVU => hne.1 V (mem_subcubesAt_of_subset_general hV hVU), fun z hz => ?_⟩
      exact hne.2 z ((TriadicCube.mem_toIntegerCube_vertices _ z).2 hz)
    have hX : ((3 : ℝ) ^ m) ^ (s / L) ≤ ((3 : ℝ) ^ n) ^ s := by
      rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [mul_div_assoc', div_le_iff₀ hL0]
      nlinarith
    have hvol : (⟨m, 0⟩ : TriadicCube d).latticeVolume = ((3 : ℝ) ^ m) ^ d := rfl
    have hcard : (((⟨m, 0⟩ : TriadicCube d).subcubesAt n).card : ℝ) ≤ ((3 : ℝ) ^ m) ^ d := by
      have h := card_subcubesAt_mul_general (⟨m, 0⟩ : TriadicCube d) hnm
      rw [hvol] at h
      have h9 : (1 : ℝ) ≤ ((3 : ℝ) ^ n) ^ d := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have h0 : (0 : ℝ) ≤ ((⟨m, 0⟩ : TriadicCube d).subcubesAt n).card := Nat.cast_nonneg _
      nlinarith
    have hcardU : (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices.card : ℕ) : ℝ) =
        ((3 : ℝ) ^ m) ^ d := by
      rw [TriadicCube.card_toIntegerCube_vertices]
      rfl
    have he0 : 0 ≤ Real.exp (-c * ((3 : ℝ) ^ n) ^ s) := (Real.exp_pos _).le
    have hA : μ (⋃ V ∈ (⟨m, 0⟩ : TriadicCube d).subcubesAt n,
        {a | ¬ envCubeSubaddGood h a V K κ}) ≤
        ENNReal.ofReal (((3 : ℝ) ^ m) ^ d * (2 * K' * Real.exp (-c * ((3 : ℝ) ^ n) ^ s))) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (hsumle _ _ fun V hV => ?_).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity)))
      have := hcube V
      rwa [TriadicCube.scale_of_mem_subcubesAt hV] at this
    have hB : μ (⋃ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
        {a | ¬ envCubeSubaddGood h (envTranslation (-z) a) ⟨n, 0⟩ K κ}) ≤
        ENNReal.ofReal (((3 : ℝ) ^ m) ^ d * (K' * Real.exp (-c * ((3 : ℝ) ^ n) ^ s))) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (hsumle _ _ fun z _ => htr n (-z)).trans (le_of_eq (by rw [hcardU]))
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h₁ m
    have he' : Real.exp (-c * ((3 : ℝ) ^ n) ^ s) ≤ Real.exp (-c * ((3 : ℝ) ^ m) ^ (s / L)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hX hc.le
      linarith
    have h9 : (0 : ℝ) ≤ ((3 : ℝ) ^ m) ^ d := by positivity
    have h2 : ((3 : ℝ) ^ m) ^ d * Real.exp (-c * ((3 : ℝ) ^ n) ^ s) ≤
        K₁ * Real.exp (-(c / 2) * ((3 : ℝ) ^ m) ^ (s / L)) :=
      (mul_le_mul_of_nonneg_left he' h9).trans h1
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 * K' by positivity)
    have e : ((3 : ℝ) ^ m) ^ d * (2 * K' * Real.exp (-c * ((3 : ℝ) ^ n) ^ s)) +
        ((3 : ℝ) ^ m) ^ d * (K' * Real.exp (-c * ((3 : ℝ) ^ n) ^ s)) =
        3 * K' * (((3 : ℝ) ^ m) ^ d * Real.exp (-c * ((3 : ℝ) ^ n) ^ s)) := by ring
    rw [e]
    linarith
  set E : ℕ → Set (Environment d lam) := fun m => toMeasurable μ (bad m) with hE
  have hEm : ∀ m, MeasurableSet (E m) := fun m => measurableSet_toMeasurable _ _
  have hEμ : ∀ m, μ (E m) ≤ ENNReal.ofReal (3 * K' * K₁) *
      ENNReal.ofReal (Real.exp (-(c / 2) * ((3 : ℝ) ^ m) ^ (s / L))) := fun m => by
    rw [hE, measure_toMeasurable]
    exact hbadm m
  obtain ⟨hint, hle⟩ := hθmom μ E hEm hEμ
  have hfin : ∀ᵐ a ∂μ, exceptionalScale E a ≠ ∞ :=
    ae_exceptionalScale_ne_top μ E _ ENNReal.ofReal_ne_top ((3 : ℝ) ^ (s / L)) (c / 2)
      (Real.one_lt_rpow (by norm_num) hs'0) (by positivity) (fun m => by
        rw [Real.rpow_pow_comm (show (0 : ℝ) ≤ 3 by norm_num) (s / L) m]
        exact hEμ m)
  have hos := isOs_toReal_of_exp_moment hθ hint hle
  refine ⟨fun a => 3 * (exceptionalScale E a).toReal,
    ((measurable_exceptionalScale E hEm).ennreal_toReal).const_mul 3,
    fun a => by positivity, IsOs.const_mul (by norm_num) hos, ?_⟩
  filter_upwards [hfin] with a ha m hm
  have hlt : exceptionalScale E a < 3 ^ m := by
    have h1 : (exceptionalScale E a).toReal < (3 : ℝ) ^ m := by
      have := ENNReal.toReal_nonneg (a := exceptionalScale E a)
      have h3 : (0 : ℝ) < 3 ^ m := by positivity
      linarith
    rw [← ENNReal.ofReal_toReal ha, show (3 : ℝ≥0∞) ^ m = ENNReal.ofReal ((3 : ℝ) ^ m) by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h1
  have hnot : a ∉ bad m := by
    intro hb
    have haE : a ∈ E m := subset_toMeasurable μ (bad m) hb
    have h3 : (3 : ℝ≥0∞) ^ m ≤ exceptionalScale E a := by
      unfold exceptionalScale
      exact le_iSup_of_le m (by rw [if_pos haE])
    exact absurd hlt (not_lt.2 h3)
  by_contra h
  exact hnot (by rw [hbad]; exact h)


/-- A prescribed origin-cube tail yields a common mesoscopic scale with exponent `s / L`, for the
law of the environment. -/
theorem exists_envCubeBoundN_general_of_tail [NeZero d] (h : SourceAssumptions d lam P₀)
    {K κ s c₀ K₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K₀)
    (htail : ∀ m : ℕ, (envP h) {a | ¬ envCubeSubaddGood h a ⟨m, 0⟩ K κ} ≤
      ENNReal.ofReal (K₀ * Real.exp (-c₀ * ((3 : ℝ) ^ m) ^ s)))
    {L : ℕ} (hL : 0 < L) (nf : ℕ → ℕ) (hnf : ∀ m, nf m ≤ m ∧ m ≤ L * nf m) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ N : Environment d lam → ℝ,
      Measurable N ∧ (∀ a, 0 ≤ N a) ∧ IsOs (envP h) N (s / L) θ ∧
        ∀ᵐ a ∂(envP h), ∀ m : ℕ, N a ≤ 3 ^ m →
          (∀ V : TriadicCube d, V.scale = nf m →
            V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
          ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            envCubeSubaddGood h (envTranslation (-z) a) ⟨nf m, 0⟩ K κ := by
  obtain ⟨θ, hθ, hN⟩ :=
    exists_envCubeBoundN_general_of_tail_unif (lam := lam) h.two_le h.supercritical
      (K := K) (κ := κ) hs0 hs1 hc₀ hK₀ hL nf hnf
  exact ⟨θ, hθ, hN P₀ h rfl htail⟩

/-- **Definition 5.12 and Proposition 5.13 of Armstrong and Dario for a general mesoscopic scale,
with conductances, uniformly in the law** (given the decay `h59` of Lemma 5.9): the constants
`K, κ, r, θ` are chosen before the law. -/
theorem exists_envCubeBoundN_general_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    {L : ℕ} (hL : 0 < L) (nf : ℕ → ℕ) (hnf : ∀ m, nf m ≤ m ∧ m ≤ L * nf m) :
    ∃ K κ r θ : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < r ∧ 0 < θ ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∃ N : Environment d lam → ℝ, Measurable N ∧ (∀ a, 0 ≤ N a) ∧ IsOs (envP h) N r θ ∧
        ∀ᵐ a ∂(envP h), ∀ m : ℕ, N a ≤ 3 ^ m →
          (∀ V : TriadicCube d, V.scale = nf m →
            V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
          ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            envCubeSubaddGood h (envTranslation (-z) a) ⟨nf m, 0⟩ K κ := by
  obtain ⟨K, κ, s, c, K', hK, hκ0, hκ1, hs0, hs1, hc, hK', htail⟩ :=
    exists_envCubeSubaddGood_tail_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨θ, hθ, hN⟩ :=
    exists_envCubeBoundN_general_of_tail_unif (lam := lam) hd hpc (K := K) (κ := κ) hs0 hs1 hc
      hK' hL nf hnf
  refine ⟨K, κ, s / L, θ, hK, hκ0, hκ1, ?_, hθ, fun P₀ h hp h59 =>
    hN P₀ h hp (htail P₀ h hp h59)⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  positivity


/-- **Definition 5.12 and Proposition 5.13 of Armstrong and Dario for a general mesoscopic scale,
with conductances** (given the decay `h59` of Lemma 5.9): a random scale `𝒩 ≤ O_r(θ)` for the law
of the environment above which `envCubeSubaddGood` holds on every triadic cube of scale `nf m`
contained in `□_m`, and on `□_{nf m}` in the environment translated by `-z` for every
`z ∈ □_m`. -/
theorem exists_envCubeBoundN_general_of_decay [NeZero d] (h : SourceAssumptions d lam P₀)
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l)
    {L : ℕ} (hL : 0 < L) (nf : ℕ → ℕ) (hnf : ∀ m, nf m ≤ m ∧ m ≤ L * nf m) :
    ∃ K κ r θ : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < r ∧ 0 < θ ∧
      ∃ N : Environment d lam → ℝ, Measurable N ∧ (∀ a, 0 ≤ N a) ∧ IsOs (envP h) N r θ ∧
        ∀ᵐ a ∂(envP h), ∀ m : ℕ, N a ≤ 3 ^ m →
          (∀ V : TriadicCube d, V.scale = nf m →
            V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
          ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            envCubeSubaddGood h (envTranslation (-z) a) ⟨nf m, 0⟩ K κ := by
  obtain ⟨K, κ, r, θ, hK, hκ0, hκ1, hr, hθ, hN⟩ :=
    exists_envCubeBoundN_general_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉) hL nf hnf
  exact ⟨K, κ, r, θ, hK, hκ0, hκ1, hr, hθ, hN P₀ h rfl h59⟩

/-- **Definition 5.12 and Proposition 5.13 of Armstrong and Dario, with conductances**
(given the decay `h59` of Lemma 5.9), with `n = ⌈m/4⌉`. -/
theorem exists_envCubeBoundN_of_decay [NeZero d] (h : SourceAssumptions d lam P₀)
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K κ r θ : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < r ∧ 0 < θ ∧
      ∃ N : Environment d lam → ℝ, Measurable N ∧ (∀ a, 0 ≤ N a) ∧ IsOs (envP h) N r θ ∧
        ∀ᵐ a ∂(envP h), ∀ m : ℕ, N a ≤ 3 ^ m →
          (∀ V : TriadicCube d, V.scale = (m + 3) / 4 →
            V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
          ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            envCubeSubaddGood h (envTranslation (-z) a) ⟨(m + 3) / 4, 0⟩ K κ :=
  exists_envCubeBoundN_general_of_decay h hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 h59 (L := 4) (by norm_num)
    (fun m => (m + 3) / 4) (fun m => ⟨by omega, by omega⟩)

end Rigidity.Conductance
