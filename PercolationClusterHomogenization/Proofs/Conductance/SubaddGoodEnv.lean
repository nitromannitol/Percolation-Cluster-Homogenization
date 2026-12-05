import PercolationClusterHomogenization.Proofs.Conductance.MinimalSetBounds
import PercolationClusterHomogenization.Proofs.Conductance.SubaddTailEnv
import PercolationClusterHomogenization.Proofs.Conductance.RhoSubadditiveEnv
import PercolationClusterHomogenization.Proofs.Conductance.SIUpgradeEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSubaddRates

/-!
# The good event of Proposition 5.2 with conductances

The weighted version of `CubeSubaddGood` and of the two deterministic lemmas of
`Proofs/Cluster/GeneralSubaddTail.lean` that lead to it.

* `envCubeSubaddGood h a V K κ`: the partition of `openEdges a` exists and resolves `V`, and
  `|μ(V, q) + (1/2) q · ā⁻¹ q|`, `|ν(V, ā⁻¹ q) - (1/2) q · ā⁻¹ q|` are at most
  `K |q|² κ^{scale V}` for every `q`. The rate is called `κ`: the unit name `lam` is the lower
  bound of the conductances here.
* `envCubeSubaddGood_of_bounds`, `envCubeSubaddGood_of_sizeLe`: Lemma 5.3 on the event of small
  partition cubes, from `env_cube_minimalset`, `envCubeComparisonError_le_of_sizeLe` and
  `envCubeMuBound_le_of_sizeLe` (so the conductance enters through the constants of those).
* `envCubeRhoCap_le`, `envRhoSubaddConst_le`: the polynomial bounds in `w = 3^ℓ` of the constants
  of Lemma 5.11, with the constants `d S² d + λ⁻¹ d² K² + 1` and
  `d (m_λ (1 + 8 d e) / 2 + 3^d/2 S² (8 d e + 1))`, `m_λ = envMuSubaddConst d lam`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}

/-- The good event of Proposition 5.2 at a triadic cube `V` with conductances, with constant `K`
and rate `κ`. -/
def envCubeSubaddGood [NeZero d] (h : SourceAssumptions d lam P₀) (a : Environment d lam)
    (V : TriadicCube d) (K κ : ℝ) : Prop :=
  PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V ∧
    (∀ q : Fin d → ℝ, |envCubeMu a V q + 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i| ≤
      K * (∑ i, q i ^ 2) * κ ^ V.scale) ∧
    ∀ q : Fin d → ℝ,
      |envCubeNu a V ((envCubeAhom h)⁻¹ *ᵥ q) - 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i| ≤
        K * (∑ i, q i ^ 2) * κ ^ V.scale

/-- The energy-defect comparison with separate bounds on the boundary error and the moment of the
partition sizes, with conductances. -/
theorem envCubeSubaddGood_of_bounds [NeZero d] (h : SourceAssumptions d lam P₀)
    {a : Environment d lam} {U : TriadicCube d}
    (hP : PartitionEvent (openEdges a)) (hU : PartitionResolved (openEdges a) U) {S : ℝ}
    (hS0 : 0 ≤ S) (hSb : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|)
    {T Yb Λb B κ : ℝ} (hρ : envCubeRho h a U ≤ T)
    (hY : envCubeComparisonError a U ≤ Yb) (hΛ : envCubeMuBound a U ≤ Λb)
    (hB : T + d * Yb * S + d / 2 * (2 * d * Yb * S +
        √(4 * d * (Λb + 1) * (T + Yb * S))) ≤ B * κ ^ U.scale) :
    envCubeSubaddGood h a U B κ := by
  have hY0 := envCubeComparisonError_nonneg a U
  have hΛ0 := envCubeMuBound_nonneg a U
  have hΛb0 := hΛ0.trans hΛ
  have hρ0 := envCubeRho_nonneg h a U
  have hsq : √(4 * d * (envCubeMuBound a U + 1) *
      (envCubeRho h a U + envCubeComparisonError a U * S)) ≤
      √(4 * d * (Λb + 1) * (T + Yb * S)) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : envCubeRho h a U + envCubeComparisonError a U * S ≤ T + Yb * S :=
      add_le_add hρ (mul_le_mul_of_nonneg_right hY hS0)
    have h2 : 0 ≤ envCubeRho h a U + envCubeComparisonError a U * S := by positivity
    have h3 : 4 * d * (envCubeMuBound a U + 1) ≤ 4 * d * (Λb + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul h3 h1 h2 (by positivity)
  have hYS : envCubeComparisonError a U * S ≤ Yb * S := mul_le_mul_of_nonneg_right hY hS0
  have k2 : 2 * d * envCubeComparisonError a U * S ≤ 2 * d * Yb * S := by
    have := mul_le_mul_of_nonneg_left hYS (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  have hT0 : 0 ≤ T := hρ0.trans hρ
  have hYb0 : 0 ≤ Yb := hY0.trans hY
  have hμb : d / 2 * (2 * d * envCubeComparisonError a U * S +
      √(4 * d * (envCubeMuBound a U + 1) *
        (envCubeRho h a U + envCubeComparisonError a U * S))) ≤ B * κ ^ U.scale := by
    have k : d / 2 * (2 * d * envCubeComparisonError a U * S +
        √(4 * d * (envCubeMuBound a U + 1) *
          (envCubeRho h a U + envCubeComparisonError a U * S))) ≤
        d / 2 * (2 * d * Yb * S + √(4 * d * (Λb + 1) * (T + Yb * S))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 0 ≤ T + d * Yb * S := by positivity
    linarith
  have hνb : envCubeRho h a U + d * envCubeComparisonError a U * S +
      d / 2 * (2 * d * envCubeComparisonError a U * S +
        √(4 * d * (envCubeMuBound a U + 1) *
          (envCubeRho h a U + envCubeComparisonError a U * S))) ≤ B * κ ^ U.scale := by
    have k1 : d * envCubeComparisonError a U * S ≤ d * Yb * S := by
      have := mul_le_mul_of_nonneg_left hYS (Nat.cast_nonneg d)
      linarith
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k2 hsq) (by positivity : (0 : ℝ) ≤ d / 2)
    linarith
  have hq0 : ∀ q : Fin d → ℝ, 0 ≤ ∑ i, q i ^ 2 := fun q =>
    Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  refine ⟨hP, hU, fun q => ?_, fun q => ?_⟩
  · calc _ ≤ _ := (env_cube_minimalset h hP hU hS0 hSb q).1
      _ ≤ B * κ ^ U.scale * ∑ i, q i ^ 2 := mul_le_mul_of_nonneg_right hμb (hq0 q)
      _ = B * (∑ i, q i ^ 2) * κ ^ U.scale := by ring
  · calc _ ≤ _ := (env_cube_minimalset h hP hU hS0 hSb q).2
      _ ≤ B * κ ^ U.scale * ∑ i, q i ^ 2 := mul_le_mul_of_nonneg_right hνb (hq0 q)
      _ = B * (∑ i, q i ^ 2) * κ ^ U.scale := by ring

/-- **Lemma 5.3 on the event of small partition cubes, with conductances**: if the partition cubes
of `U` have scale at most `ℓ ≤ scale U` and `ρ(U) ≤ T`, then `U` is in the good event of
Proposition 5.2 with the bound computed from `T`, `Yc(ℓ) 3^{-scale U/2}`
(`Yc = envComparisonCap d lam ℓ`) and `λ⁻¹ d² K² 3^{2ℓ(d-1)}`. -/
theorem envCubeSubaddGood_of_sizeLe [NeZero d] (h : SourceAssumptions d lam P₀) (hd : 0 < d)
    {a : Environment d lam} {U : TriadicCube d} {ℓ : ℕ}
    (hSL : PartitionSizeLe (openEdges a) U ℓ) (hℓU : ℓ ≤ U.scale) {S : ℝ} (hS0 : 0 ≤ S)
    (hSb : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) {T B κ : ℝ}
    (hρ : envCubeRho h a U ≤ T)
    (hB : T + d * (envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ U.scale))) * S +
      d / 2 * (2 * d * (envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ U.scale))) * S +
        √(4 * d * ((lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 *
            ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1))) + 1) *
          (T + envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ U.scale)) * S))) ≤
        B * κ ^ U.scale) :
    envCubeSubaddGood h a U B κ :=
  envCubeSubaddGood_of_bounds h hSL.1 (hSL.resolved subset_rfl hℓU) hS0 hSb hρ
    (envCubeComparisonError_le_of_sizeLe hd hSL)
    (envCubeMuBound_le_of_sizeLe hSL (subset_rfl : U.vertices ⊆ U.vertices)) hB

/-- `C₁(ℓ) ≤ (d S² d + λ⁻¹ d² K² + 1) w^{2d}`, `w = 3^ℓ`. -/
theorem envCubeRhoCap_le (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (S : ℝ) (ℓ : ℕ) :
    envCubeRhoCap d lam S ℓ ≤ (d * S ^ 2 * d + (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2) +
      1) * ((3 : ℝ) ^ ℓ) ^ (2 * d) := by
  unfold envCubeRhoCap
  have h1 := one_le_three_pow_pow ℓ (2 * d)
  have h2 : ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) ≤ ((3 : ℝ) ^ ℓ) ^ (2 * d) :=
    three_pow_pow_le_pow (by omega)
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
  have ha : 0 ≤ (d : ℝ) * S ^ 2 * d := by positivity
  have hb : 0 ≤ (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- `C(ℓ) ≤ A w^{2d+1}`, `w = 3^ℓ`, with the constant
`A = d (m_λ (1 + 8 d e) / 2 + 3^d/2 S² (8 d e + 1))`. -/
theorem envRhoSubaddConst_le (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (S : ℝ) (ℓ : ℕ) :
    envRhoSubaddConst d lam S ℓ ≤ d * (envMuSubaddConst d lam * (1 + 8 * d * Real.exp 1) / 2 +
      3 ^ d / 2 * S ^ 2 * (8 * d * Real.exp 1 + 1)) * ((3 : ℝ) ^ ℓ) ^ (2 * d + 1) := by
  unfold envRhoSubaddConst
  set w : ℝ := (3 : ℝ) ^ ℓ with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (by norm_num)
  have hκ : 2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1) ≤ 8 * d * Real.exp 1 * w := by
    rw [pow_succ, ← hw]
    have : (0 : ℝ) ≤ 2 * d * Real.exp 1 := by positivity
    nlinarith
  have hκ0 : 0 ≤ 2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1) := by positivity
  have p1 : w ^ (2 * (d - 1)) ≤ w ^ (2 * d + 1) := three_pow_pow_le_pow (by omega)
  have p2 : w ^ (2 * d) * w = w ^ (2 * d + 1) := by rw [pow_succ]
  have p3 : w ≤ w ^ (2 * d + 1) := by
    have := three_pow_pow_le_pow (ℓ := ℓ) (show 1 ≤ 2 * d + 1 by omega)
    rwa [pow_one] at this
  have hmu := envMuSubaddConst_nonneg d lam
  have hS2 : 0 ≤ (3 : ℝ) ^ d / 2 * S ^ 2 := by positivity
  have k1 : w ^ (2 * d) * (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1)) ≤
      8 * d * Real.exp 1 * w ^ (2 * d + 1) := by
    rw [← p2]
    have := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ w ^ (2 * d))
    nlinarith
  have k2 : 2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1) + 1 ≤
      (8 * d * Real.exp 1 + 1) * w ^ (2 * d + 1) := by
    have h1 : 1 ≤ w ^ (2 * d + 1) := one_le_three_pow_pow ℓ _
    have h8 : 0 ≤ 8 * d * Real.exp 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left p3 h8]
  have k3 : envMuSubaddConst d lam * (w ^ (2 * (d - 1)) + w ^ (2 * d) *
      (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1))) ≤
      envMuSubaddConst d lam * ((1 + 8 * d * Real.exp 1) * w ^ (2 * d + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hmu
  have k4 := mul_le_mul_of_nonneg_left k2 hS2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have k5 : envMuSubaddConst d lam * (w ^ (2 * (d - 1)) + w ^ (2 * d) *
      (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1))) / 2 +
      3 ^ d / 2 * S ^ 2 * (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1) + 1) ≤
      (envMuSubaddConst d lam * (1 + 8 * d * Real.exp 1) / 2 +
        3 ^ d / 2 * S ^ 2 * (8 * d * Real.exp 1 + 1)) * w ^ (2 * d + 1) := by
    nlinarith
  calc (d : ℝ) * (envMuSubaddConst d lam * (w ^ (2 * (d - 1)) + w ^ (2 * d) *
        (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1))) / 2 +
        3 ^ d / 2 * S ^ 2 * (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1) + 1))
      ≤ d * ((envMuSubaddConst d lam * (1 + 8 * d * Real.exp 1) / 2 +
        3 ^ d / 2 * S ^ 2 * (8 * d * Real.exp 1 + 1)) * w ^ (2 * d + 1)) :=
        mul_le_mul_of_nonneg_left k5 hd0
    _ = _ := by ring

end Rigidity.Conductance
