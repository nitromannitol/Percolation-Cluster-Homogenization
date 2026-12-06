import PercolationClusterHomogenization.Proofs.Conductance.MinimalSet

/-!
# Lemma 5.3 of Armstrong and Dario with conductances: the quantities `ω`, `ρ` and the bounds

Continuation of `MinimalSet.lean` (see there for the statements and the constants that change
with the conductances). For a triadic cube `U` and an environment `a`,
`ω(U, q) = ν(U, ā⁻¹ q) - μ(U, q) - q · ā⁻¹ q` (`envCubeOmega`), `ā = envCubeAhom h`, and
`ρ(U) = sup_q |q|⁻² ω(U, q)₊` (`envCubeRho`). Lemma 5.3 (display (5.6)) is `env_cube_minimalset`,
with `Y(U) = envCubeComparisonError` and `Λ(U) = envCubeMuBound`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The quantity `ω(U, q)` of Armstrong and Dario** (Section 5, before Lemma 5.3), with
conductances: `ν(U, ā⁻¹ q) - μ(U, q) - q · ā⁻¹ q`, with `ν` and `μ` replaced by `0` off the event
that the partition exists and resolves `U`. -/
noncomputable def envCubeOmega [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (U : TriadicCube d)
    (q : Fin d → ℝ) : ℝ :=
  ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
      envCubeNu a U ((envCubeAhom h)⁻¹ *ᵥ q) else 0) +
    (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
      -envCubeMu a U q else 0)) -
    ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i

/-- **The quantity `ρ(U) = sup_q |q|⁻² ω(U, q)₊`** of Armstrong and Dario (display (5.6)), with
conductances. -/
noncomputable def envCubeRho [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (U : TriadicCube d) : ℝ :=
  ⨆ q : Fin d → ℝ, max (envCubeOmega h a U q) 0 / ∑ i, q i ^ 2

/-- `q ↦ ω(U, q)` is a quadratic form. -/
theorem isSlopeQuadratic_envCubeOmega [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (U : TriadicCube d) :
    IsSlopeQuadratic (envCubeOmega h a U) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdot := isSlopeQuadratic_dotProduct_mulVec (envCubeAhom h)⁻¹
  by_cases hc : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U
  · have e : envCubeOmega h a U = fun q =>
        (envCubeNu a U ((envCubeAhom h)⁻¹ *ᵥ q) + -envCubeMu a U q) -
          ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := by
      funext q
      simp only [envCubeOmega, if_pos hc]
    rw [e]
    exact (((isSlopeQuadratic_envCubeNu a U).comp_mulVec _).add
      (isSlopeQuadratic_envCubeMu hd hc.1 hc.2).neg).sub hdot
  · have e : envCubeOmega h a U = fun q =>
        ((fun _ => (0 : ℝ)) q + (fun _ => (0 : ℝ)) q) -
          ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := by
      funext q
      simp only [envCubeOmega, if_neg hc]
    rw [e]
    exact (isSlopeQuadratic_zero.add isSlopeQuadratic_zero).sub hdot

/-- The ratios `ω₊(U, q) / |q|²` are bounded above. -/
theorem bddAbove_envCubeOmega_ratio [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (U : TriadicCube d) :
    BddAbove (Set.range fun q : Fin d → ℝ => max (envCubeOmega h a U q) 0 / ∑ i, q i ^ 2) :=
  bddAbove_max_div_of_isSlopeQuadratic (isSlopeQuadratic_envCubeOmega h a U)

/-- `ρ` is nonnegative. -/
theorem envCubeRho_nonneg [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (U : TriadicCube d) :
    0 ≤ envCubeRho h a U := by
  have hb := le_ciSup (bddAbove_envCubeOmega_ratio h a U) 0
  rw [envCubeRho]
  simpa using hb

/-- `ω(U, q) ≤ ρ(U) |q|²`. -/
theorem envCubeOmega_le_envCubeRho_mul [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (U : TriadicCube d)
    (q : Fin d → ℝ) : envCubeOmega h a U q ≤ envCubeRho h a U * ∑ i, q i ^ 2 := by
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (q i) : 0 ≤ ∑ i, q i ^ 2).eq_or_lt with h0 | hpos
  · have hq : q = 0 := funext fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (q j)).1 h0.symm i
        (Finset.mem_univ i)
      simpa using this
    rw [hq, (isSlopeQuadratic_envCubeOmega h a U).apply_zero]
    simp
  · have hb := le_ciSup (bddAbove_envCubeOmega_ratio h a U) q
    rw [div_le_iff₀ hpos] at hb
    exact (le_max_left _ _).trans hb

/-- **The comparison of `μ` and `ν` for `ω`**: on the partition event and for a resolved cube,
`ω(U, q) ≥ -d S Y(U) |q|²`, where `S` bounds the `ℓ¹` operator norm of `ā⁻¹`. -/
theorem neg_le_envCubeOmega [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {S : ℝ}
    (hS : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|)
    (q : Fin d → ℝ) :
    -(d * S * envCubeComparisonError a U * ∑ i, q i ^ 2) ≤ envCubeOmega h a U q := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U := ⟨hP, hU⟩
  have hcmp := sum_mul_le_neg_envCubeMu_add_envCubeNu_add_mul hd hP hU q
    ((envCubeAhom h)⁻¹ *ᵥ q)
  have hY0 := envCubeComparisonError_nonneg a U
  have hQ0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : (∑ i, |q i|) * (∑ i, |((envCubeAhom h)⁻¹ *ᵥ q) i|) * envCubeComparisonError a U ≤
      (∑ i, |q i|) * (S * ∑ i, |q i|) * envCubeComparisonError a U :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS q) hQ0) hY0
  have h2 : (∑ i, |q i|) ^ 2 ≤ d * ∑ i, q i ^ 2 := sq_sum_abs_le_card_mul q
  have hS0 : 0 ≤ S := by
    by_contra hneg
    have := hS (Pi.single ⟨0, hd⟩ 1)
    have hpos : 0 < ∑ i, |(Pi.single ⟨0, hd⟩ 1 : Fin d → ℝ) i| := by
      rw [Finset.sum_eq_single ⟨0, hd⟩
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj, abs_zero]) (by simp)]
      simp
    have : S * ∑ i, |(Pi.single ⟨0, hd⟩ 1 : Fin d → ℝ) i| < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hneg) hpos
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      abs_nonneg (((envCubeAhom h)⁻¹ *ᵥ (Pi.single ⟨0, hd⟩ 1 : Fin d → ℝ)) i)]
  have h3 : (∑ i, |q i|) * (S * ∑ i, |q i|) * envCubeComparisonError a U ≤
      d * S * envCubeComparisonError a U * ∑ i, q i ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hS0 hY0)
    nlinarith
  simp only [envCubeOmega, if_pos hc]
  linarith

/-- **Lemma 5.3 of Armstrong and Dario** (display (5.6), on the partition event, for a resolved
cube, with conductances): with `Y(U)` the error of the comparison of `μ` and `ν`
(`envCubeComparisonError`), `Λ(U)` the bound of `-μ(U, ·)` from Lemma 4.4 (`envCubeMuBound`) and
`S` an `ℓ¹` operator bound of `ā⁻¹`,
`|μ(U, q) + (1/2) q · ā⁻¹ q| ≤ (d/2) (2 d Y S + √(4 d (Λ + 1) (ρ(U) + Y S))) |q|²` and
`|ν(U, ā⁻¹ q) - (1/2) q · ā⁻¹ q| ≤
  (ρ(U) + d Y S + (d/2) (2 d Y S + √(4 d (Λ + 1) (ρ(U) + Y S)))) |q|²`. -/
theorem env_cube_minimalset [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|)
    (q : Fin d → ℝ) :
    |envCubeMu a U q + 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i| ≤
        d / 2 * (2 * d * envCubeComparisonError a U * S +
          √(4 * d * (envCubeMuBound a U + 1) *
            (envCubeRho h a U + envCubeComparisonError a U * S))) * ∑ i, q i ^ 2 ∧
      |envCubeNu a U ((envCubeAhom h)⁻¹ *ᵥ q) - 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i| ≤
        (envCubeRho h a U + d * envCubeComparisonError a U * S +
          d / 2 * (2 * d * envCubeComparisonError a U * S +
            √(4 * d * (envCubeMuBound a U + 1) *
              (envCubeRho h a U + envCubeComparisonError a U * S)))) * ∑ i, q i ^ 2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U := ⟨hP, hU⟩
  set Y := envCubeComparisonError a U with hY
  have hY0 : 0 ≤ Y := envCubeComparisonError_nonneg a U
  have hg : IsSlopeQuadratic fun q => -envCubeMu a U q :=
    (isSlopeQuadratic_envCubeMu hd hP hU).neg
  have hΛ0 := envCubeMuBound_nonneg a U
  have hρ := envCubeRho_nonneg h a U
  have hcomp : ∀ p' q' : Fin d → ℝ, ∑ i, q' i * p' i ≤
      -envCubeMu a U q' + envCubeNu a U p' + Y * ((∑ i, |p' i|) * ∑ i, |q' i|) := fun p' q' => by
    have hh := sum_mul_le_neg_envCubeMu_add_envCubeNu_add_mul hd hP hU q' p'
    linarith
  have hup : ∀ r : Fin d → ℝ, -envCubeMu a U r ≤ (envCubeMuBound a U + 1) * ∑ i, r i ^ 2 :=
    fun r => by
      have hh := neg_envCubeMu_le_envCubeMuBound_mul hd hP hU r
      have hr : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
  have hω : ∀ q' : Fin d → ℝ, envCubeNu a U ((envCubeAhom h)⁻¹ *ᵥ q') + -envCubeMu a U q' -
      ∑ i, q' i * ((envCubeAhom h)⁻¹ *ᵥ q') i ≤ envCubeRho h a U * ∑ i, q' i ^ 2 :=
    fun q' => by
      have hh := envCubeOmega_le_envCubeRho_mul h a U q'
      simp only [envCubeOmega, if_pos hc] at hh
      exact hh
  have hmain := abs_slopeQuadratic_sub_half_le hd hg (envCubeAhom h)⁻¹ hS0 hS hY0
    (by positivity : (0 : ℝ) < envCubeMuBound a U + 1) hρ hcomp hup hω q
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [show envCubeMu a U q + 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i =
      -(-envCubeMu a U q - 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i) by ring, abs_neg]
    exact hmain
  · have hlow := neg_le_envCubeOmega h hP hU hS q
    have hupω := envCubeOmega_le_envCubeRho_mul h a U q
    simp only [envCubeOmega, if_pos hc] at hlow hupω
    rw [← hY] at hlow
    rw [abs_le] at hmain ⊢
    obtain ⟨hm1, hm2⟩ := hmain
    have k1 : 0 ≤ envCubeRho h a U * ∑ i, q i ^ 2 := mul_nonneg hρ hq0
    have k2 : 0 ≤ d * Y * S * ∑ i, q i ^ 2 := by positivity
    constructor <;> nlinarith

end Rigidity.Conductance
