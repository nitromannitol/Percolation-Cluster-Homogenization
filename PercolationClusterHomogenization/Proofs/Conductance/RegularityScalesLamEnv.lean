import PercolationClusterHomogenization.Proofs.Cluster.GeneralRegularityScales
import PercolationClusterHomogenization.Proofs.Conductance.RHPartitionEnv

/-!
# The minimal scales of the reverse Hölder cells and of the reach, with conductances

The weighted version of `Proofs/Cluster/GeneralRegularityScales.lean` (Armstrong and Dario,
Definition 3.7 with Propositions 2.1 and 2.4) for conductances in `{0} ∪ [λ, 1]`. The cells
`cube (s x) x` of the partition `𝓡` have their predecessors in the family `rhGoodLam lam A₀` of
cubes on whose children the reverse Hölder inequality holds for every environment with the given
open edges (`RHEventEnv.lean`); it is a function of the open edges, measurable and local, whose
failure probability is bounded under the law of the open edges
(`rhFailureBoundEnv_holds_with_exponent`).
The minimal scales of the stopping sizes of `rhGoodLam lam A₀` and of the reach of the partition
into good cubes (which is conductance-free) are then the unit statements: the proofs of the unit
file apply with `rhGoodLam lam A₀` for `rhGood A₀`. The constants and the scales depend on `d`, `λ`
and `p` only, and the statements are for the law `latticeBondLaw d p` of the open edges, to be
transported to the environment law by `ae_openEdges` and `IsOsBond.comp_openEdges`.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Section5 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped BigOperators Classical ENNReal

variable {d : ℕ}

/-- **The minimal scales of the reverse Hölder cells and of the reach, with conductances**
(Armstrong and Dario, Definition 3.7 with Propositions 2.1 and 2.4, every dimension): the unit
`CubeRegularityScales` with `rhGoodLam lam A₀` in place of `rhGood A₀`. -/
def CubeRegularityScalesLam (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (p : unitInterval) : Prop :=
  ∃ A₀ : ℝ, ∃ s : Configuration d → Vertex d → ℕ,
    (∀ᵐ ω ∂(latticeBondLaw d p),
      (∀ x, ∀ z ∈ cube (s ω x) x, s ω z = s ω x) ∧
      (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s ω y ≤ s ω x + 1) ∧
      ∀ (k : ℕ) (y : Vertex d), s ω y ≤ k →
        (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ ω) ∧
    ∀ t : ℝ, 0 < t → ∀ α : ℝ, 0 < α → ∃ K r θ : ℝ, 0 ≤ K ∧ 0 < r ∧ 0 < θ ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ IsOsBond d p M r θ ∧
        ∀ᵐ ω ∂(latticeBondLaw d p), ∀ m : ℕ, M ω ≤ 3 ^ m →
          ∑ x ∈ cube m (0 : Vertex d), ((3 : ℝ) ^ s ω x) ^ t ≤
              K * (cube m (0 : Vertex d)).card ∧
          (∀ x ∈ cube m (0 : Vertex d), (3 : ℝ) ^ s ω x ≤ ((3 : ℝ) ^ m) ^ α) ∧
          ∑ x ∈ cube m (0 : Vertex d), partitionReach ω x ^ ⌈t⌉₊ ≤
            ENNReal.ofReal (K * (cube m (0 : Vertex d)).card) ∧
          ∀ x ∈ cube m (0 : Vertex d), partitionReach ω x ≤ ENNReal.ofReal (((3 : ℝ) ^ m) ^ α)

/-- Reverse Hölder cell and reach scales with conductances, with their common exponent
specified. -/
def CubeRegularityScalesLamWithExponent (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (p : unitInterval) :
    Prop :=
  ∃ A₀ : ℝ, ∃ s : Configuration d → Vertex d → ℕ,
    (∀ᵐ ω ∂(latticeBondLaw d p),
      (∀ x, ∀ z ∈ cube (s ω x) x, s ω z = s ω x) ∧
      (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s ω y ≤ s ω x + 1) ∧
      ∀ (k : ℕ) (y : Vertex d), s ω y ≤ k →
        (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ ω) ∧
    ∀ t : ℝ, 0 < t → ∀ α : ℝ, 0 < α → ∃ K θ : ℝ, 0 ≤ K ∧
      0 < cubeRegularityExponent d ⌈t⌉₊ α ∧ 0 < θ ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
        IsOsBond d p M (cubeRegularityExponent d ⌈t⌉₊ α) θ ∧
        ∀ᵐ ω ∂(latticeBondLaw d p), ∀ m : ℕ, M ω ≤ 3 ^ m →
          ∑ x ∈ cube m (0 : Vertex d), ((3 : ℝ) ^ s ω x) ^ t ≤
              K * (cube m (0 : Vertex d)).card ∧
          (∀ x ∈ cube m (0 : Vertex d), (3 : ℝ) ^ s ω x ≤ ((3 : ℝ) ^ m) ^ α) ∧
          ∑ x ∈ cube m (0 : Vertex d), partitionReach ω x ^ ⌈t⌉₊ ≤
            ENNReal.ofReal (K * (cube m (0 : Vertex d)).card) ∧
          ∀ x ∈ cube m (0 : Vertex d), partitionReach ω x ≤ ENNReal.ofReal (((3 : ℝ) ^ m) ^ α)

/-- **The minimal scales of the reverse Hölder cells and of the reach, with conductances**, for
`p > p_c(d)`, `d ≥ 2`: the unit `cubeRegularityScales_holds_with_exponent` with the family
`rhGoodLam lam A₀` of good cubes. The scales are for the law of the open edges. -/
theorem cubeRegularityScalesLam_holds_with_exponent [NeZero d] (hd : 2 ≤ d)
    (lam : Set.Ioc (0 : ℝ) 1) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) : CubeRegularityScalesLamWithExponent d lam p := by
  have hd0 : 0 < d := by omega
  obtain ⟨A₀, C1, c, hC1, hc, hfail⟩ := rhFailureBoundEnv_holds_with_exponent hd lam hpc
  have hs0 := rhConcExp_pos d
  have hs1 := rhConcExp_le_one d
  set μ := latticeBondLaw d p with hμ
  set G : Configuration d → Set (TriadicCube d) := rhGoodLam lam A₀ with hG
  have hGm : ∀ T : TriadicCube d, MeasurableSet {ω | T ∈ G ω} := measurableSet_mem_rhGoodLam (lam
      := lam) A₀
  have hloc := measurableSet_not_mem_rhGoodLam_local (d := d) (lam := lam) A₀
  obtain ⟨hae, -, -⟩ := partition_estimates_general hd0 μ G hGm hC1 hc hs0 hfail
  obtain ⟨C₀, hC₀, c₀, hc₀, hq₀⟩ := exists_measure_not_mem_coarseGood_le hd hpc
  have hH : ∀ᵐ ω ∂μ, ∀ x : Vertex d,
      ∃! Q : TriadicCube d, x ∈ Q.vertices ∧ Q.IsMaximalStopping (coarseGood ω) :=
    TriadicCube.ae_existsUnique_maximal_stopping_of_side_stretched μ
      coarseGood (ENNReal.ofReal C₀) ENNReal.ofReal_ne_top 1 c₀ one_pos hc₀ fun R => by
        rw [← ENNReal.ofReal_mul hC₀]
        exact hq₀ R
  refine ⟨A₀, fun ω => stoppingScale (G ω), ?_, fun t ht α hα => ?_⟩
  · filter_upwards [hae] with ω hu
    exact ⟨fun x z hz => stoppingScale_eq_of_mem_cube hu hz,
      fun x y hxy => stoppingScale_le_of_supDist hu hxy,
      fun k y hk => mem_of_stoppingScale_le hu hk⟩
  set τ : ℕ := ⌈t⌉₊ with hτ
  have htτ : t ≤ τ := Nat.le_ceil t
  obtain ⟨K₁, θ₁, hK₁, hr₁, hθ₁, M₁, hM₁m, hM₁0, hM₁os, hM₁⟩ :=
    exists_cube_minimalScaleLocal_with_exponent hd0 p G hGm hloc hC1 hc hs0 hs1 hfail τ hα
  obtain ⟨K₂, θ₂, hK₂, hr₂, hθ₂, M₂, hM₂m, hM₂0, hM₂os, hM₂⟩ :=
    exists_cube_minimalScaleLocal_with_exponent hd0 p coarseGood measurableSet_mem_coarseGood
      measurableSet_not_mem_coarseGood_localEdge hC₀ hc₀ one_pos le_rfl hq₀ τ hα
  set r₁ : ℝ := min (rhConcExp d / ((2 * (d + τ + 1) : ℕ) : ℝ))
    (α * rhConcExp d)
  set r₂ : ℝ := min (1 / ((2 * (d + τ + 1) : ℕ) : ℝ)) (α * 1)
  change IsOsBond d p M₁ r₁ θ₁ at hM₁os
  change IsOsBond d p M₂ r₂ θ₂ at hM₂os
  set r : ℝ := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have h1 := Rigidity.Proofs.S2.IsOsBond.mono_exponent hr0 (min_le_left _ _) hM₁m hM₁os
  have h2 := Rigidity.Proofs.S2.IsOsBond.mono_exponent hr0 (min_le_right _ _) hM₂m hM₂os
  have h12 := Rigidity.Proofs.S2.IsOsBond.max hr0 (by positivity) (by positivity) hM₁m hM₂m h1 h2
  refine ⟨max K₁ K₂, _, le_max_of_le_left hK₁, hr0, by positivity,
    fun ω => max (M₁ ω) (M₂ ω), hM₁m.max hM₂m, fun ω => le_max_of_le_left (hM₁0 ω), h12, ?_⟩
  filter_upwards [hae, hH, hM₁, hM₂] with ω hu hH' hb₁ hb₂ m hm
  obtain ⟨hs₁, hz₁⟩ := hb₁ m ((le_max_left _ _).trans hm)
  obtain ⟨hs₂, hz₂⟩ := hb₂ m ((le_max_right _ _).trans hm)
  have hK : ∀ S : ℝ, S ≤ K₁ * (cube m (0 : Vertex d)).card ∨
      S ≤ K₂ * (cube m (0 : Vertex d)).card → S ≤ max K₁ K₂ * (cube m (0 : Vertex d)).card := by
    rintro S (h | h)
    · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  set S₂ : Vertex d → ℝ := fun x => TriadicCube.stoppingSize (coarseGood ω) x with hS₂
  have hS₂0 : ∀ x, 0 ≤ S₂ x := fun x => TriadicCube.stoppingSize_nonneg _ x
  have hreach : ∀ x, partitionReach ω x ≤ ENNReal.ofReal (S₂ x) :=
    partitionReach_le_stoppingSize_coarseGood hH'
  have hpow : ∀ {a : ℕ} {b : ℝ}, (3 : ℝ) ^ a ≤ b → ((3 : ℝ) ^ a) ^ t ≤ b ^ τ := by
    intro a b hab
    calc ((3 : ℝ) ^ a) ^ t ≤ ((3 : ℝ) ^ a) ^ (τ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) htτ
      _ = ((3 : ℝ) ^ a) ^ τ := Real.rpow_natCast _ τ
      _ ≤ b ^ τ := pow_le_pow_left₀ (by positivity) hab τ
  refine ⟨hK _ (Or.inl ((Finset.sum_le_sum fun x _ => hpow
      (stoppingSize_eq_stoppingScale hu x).ge).trans hs₁)),
    fun x hx => (stoppingSize_eq_stoppingScale hu x).symm.le.trans (hz₁ x hx), ?_,
    fun x hx => (hreach x).trans (ENNReal.ofReal_le_ofReal (hz₂ x hx))⟩
  calc ∑ x ∈ cube m (0 : Vertex d), partitionReach ω x ^ ⌈t⌉₊
      ≤ ∑ x ∈ cube m (0 : Vertex d), ENNReal.ofReal (S₂ x ^ τ) :=
        Finset.sum_le_sum fun x _ => by
          rw [ENNReal.ofReal_pow (hS₂0 x)]
          exact pow_le_pow_left₀ zero_le (hreach x) τ
    _ = ENNReal.ofReal (∑ x ∈ cube m (0 : Vertex d), S₂ x ^ τ) :=
        (ENNReal.ofReal_sum_of_nonneg fun x _ => pow_nonneg (hS₂0 x) τ).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hK _ (Or.inr hs₂))

/-- The existential-exponent form of the reverse Hölder regularity scales with conductances. -/
theorem cubeRegularityScalesLam_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) : CubeRegularityScalesLam d lam p := by
  obtain ⟨A₀, s, hcell, hscale⟩ := cubeRegularityScalesLam_holds_with_exponent hd lam hpc
  refine ⟨A₀, s, hcell, fun t ht α hα => ?_⟩
  obtain ⟨K, θ, hK, hr, hθ, M, hMm, hM0, hos, hprop⟩ := hscale t ht α hα
  exact ⟨K, _, θ, hK, hr, hθ, M, hMm, hM0, hos, hprop⟩

/-- At moment order `2d` and size cap `1/2`, the reverse Hölder cell and reach bounds
hold above one scale with a stretched exponent depending only on the dimension, with
conductances. -/
theorem cubeRegularityScalesLam_fixed_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ A₀ : ℝ, ∃ s : Configuration d → Vertex d → ℕ,
      (∀ᵐ ω ∂(latticeBondLaw d p),
        (∀ x, ∀ z ∈ cube (s ω x) x, s ω z = s ω x) ∧
        (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s ω y ≤ s ω x + 1) ∧
        ∀ (k : ℕ) (y : Vertex d), s ω y ≤ k →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ ω) ∧
      ∃ K θ : ℝ, 0 ≤ K ∧ 0 < cubeRegularityExponent d (2 * d) (1 / 2) ∧ 0 < θ ∧
        ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
          IsOsBond d p M (cubeRegularityExponent d (2 * d) (1 / 2)) θ ∧
          ∀ᵐ ω ∂(latticeBondLaw d p), ∀ m : ℕ, M ω ≤ 3 ^ m →
            ∑ x ∈ cube m (0 : Vertex d), ((3 : ℝ) ^ s ω x) ^ (2 * d) ≤
              K * (cube m (0 : Vertex d)).card ∧
            (∀ x ∈ cube m (0 : Vertex d), (3 : ℝ) ^ s ω x ≤
              ((3 : ℝ) ^ m) ^ (1 / 2 : ℝ)) ∧
            ∑ x ∈ cube m (0 : Vertex d), partitionReach ω x ^ (2 * d) ≤
              ENNReal.ofReal (K * (cube m (0 : Vertex d)).card) ∧
            ∀ x ∈ cube m (0 : Vertex d), partitionReach ω x ≤
              ENNReal.ofReal (((3 : ℝ) ^ m) ^ (1 / 2 : ℝ)) := by
  obtain ⟨A₀, s, hcell, hscale⟩ := cubeRegularityScalesLam_holds_with_exponent hd lam hpc
  have ht : 0 < (((2 * d : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 2 * d by omega)
  have h := hscale (((2 * d : ℕ) : ℝ)) ht (1 / 2) (by norm_num)
  simp only [Nat.ceil_natCast, Real.rpow_natCast] at h
  exact ⟨A₀, s, hcell, h⟩

end Rigidity.Conductance
