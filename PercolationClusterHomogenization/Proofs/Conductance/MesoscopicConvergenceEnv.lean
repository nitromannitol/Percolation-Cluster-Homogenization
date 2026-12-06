import PercolationClusterHomogenization.Proofs.Conductance.BoundNEnv
import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneInputsEnv

/-!
# The mesoscopic convergence with conductances from the uniform Proposition 5.13

The weighted version of `cubeMesoscopicConvergence_with_exponent_of_boundN`
(`Proofs/Dirichlet/GeneralScaleForms.lean`): the good events of Proposition 5.13 on the triadic
cubes of scale `⌈m/8⌉` give the mesoscopic convergence of `μ` and `ν` with the rate
`3^{-mα}`, `α = -log₃ κ / 8`, the constants of the good event being uniform.

The single hypothesis is `EnvBoundNUnif d lam prob`: it is exactly the uniform form of
`exists_envCubeBoundN_general_of_decay` (`BoundNEnv.lean`) with `L = 8` and `nf m = ⌈m/8⌉`, i.e.
its conclusion with the constants `K κ r θ` quantified before the law, for laws with occupation
probability `prob`, where the input `h59` of Lemma 5.9 is replaced by its uniform value
(`∃ C₉ σ₉ ρ₉ N₉, ∀ P₀ h, openProbability P₀ = prob → h59`) and the tail constants of
`exists_envCubeSubaddGood_tail_of_decay` by their uniform values.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Definition 5.12 and Proposition 5.13 with conductances, uniform form**: the conclusion of
`exists_envCubeBoundN_general_of_decay` with `L = 8`, `nf m = ⌈m/8⌉`, with the constants
`K, κ, r, θ` chosen before the law. -/
def EnvBoundNUnif (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1) (prob : unitInterval) : Prop :=
  ∃ K κ r θ : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < r ∧ 0 < θ ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∃ N : Environment d lam → ℝ, Measurable N ∧ (∀ a, 0 ≤ N a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) N r θ ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ m : ℕ, N a ≤ 3 ^ m →
        (∀ V : TriadicCube d, V.scale = (m + 7) / 8 →
          V.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → envCubeSubaddGood h a V K κ) ∧
        ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
          envCubeSubaddGood h (envTranslation (-z) a) ⟨(m + 7) / 8, 0⟩ K κ

/-- **The mesoscopic convergence of `μ` and `ν` for `ā = σ I`, `c ≤ σ ≤ c⁻¹`**, from the uniform
good events of Proposition 5.13. -/
theorem envMesoscopicConvergence_of_unif [NeZero d] {prob : unitInterval} {c : ℝ} (hc : 0 < c)
    (hbound : EnvBoundNUnif d lam prob) : EnvMesoscopicConvergence d lam prob c := by
  obtain ⟨K, κ, r, θ, hK, hκ0, hκ1, hr, hθ, hb⟩ := hbound
  set β := -Real.logb 3 κ with hβ
  have hβ0 : 0 < β := by
    rw [hβ, neg_pos]
    exact Real.logb_neg (by norm_num) hκ0 hκ1
  set Cm := max (max K (K * (c⁻¹) ^ 2)) θ with hCm
  have hCm0 : 0 < Cm := lt_of_lt_of_le hθ (le_max_right _ _)
  refine ⟨r, β / 8, Cm, hr, by positivity, hCm0, ?_⟩
  intro P₀ h hprob σ hσ1 hσ2 hA
  obtain ⟨N, hNm, hN0, hNos, hN⟩ := hb P₀ h hprob
  have hσ0 : 0 < σ := hc.trans_le hσ1
  have hA' : envCubeAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← envAhom_eq_envCubeAhom]
    exact hA
  have hσsq : σ ^ 2 ≤ (c⁻¹) ^ 2 := pow_le_pow_left₀ hσ0.le hσ2 2
  refine ⟨N, hNm, hN0, IsOs.mono_scale hr hθ (le_max_right _ _) hNm hNos, ?_⟩
  filter_upwards [hN] with a hω m hm T hT hTU q ξ
  have hgood := (hω m hm).1 T hT hTU
  obtain ⟨-, -, hμb, hνb⟩ := hgood
  have hrate : κ ^ T.scale ≤ (3 : ℝ) ^ (-(β / 8 * m)) := by
    have hκ : κ = (3 : ℝ) ^ (Real.logb 3 κ) := (Real.rpow_logb (by norm_num) (by norm_num)
      hκ0).symm
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [hT]
    have hm8 : (m : ℝ) ≤ 8 * ((m + 7) / 8 : ℕ) := by exact_mod_cast (show m ≤ 8 * ((m + 7) / 8) by
      omega)
    have : -β = Real.logb 3 κ := by rw [hβ, neg_neg]
    rw [← this]
    nlinarith
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hξ0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hκS : 0 ≤ κ ^ T.scale := by positivity
  rw [envAhom_eq_envCubeAhom]
  constructor
  · refine (hμb q).trans ?_
    calc K * (∑ i, q i ^ 2) * κ ^ T.scale ≤ K * (∑ i, q i ^ 2) * (3 : ℝ) ^ (-(β / 8 * m)) :=
          mul_le_mul_of_nonneg_left hrate (by positivity)
      _ ≤ Cm * (∑ i, q i ^ 2) * (3 : ℝ) ^ (-(β / 8 * m)) := by
          gcongr
          exact (le_max_left _ _).trans (le_max_left _ _)
  · have hinv : (envCubeAhom h)⁻¹ *ᵥ (σ • ξ) = ξ := by
      rw [hA', Dirichlet.inv_smul_one_eq hσ0.ne', Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
        inv_mul_cancel₀ hσ0.ne', one_smul]
    have h2 := hνb (σ • ξ)
    rw [hinv] at h2
    have e1 : 1 / 2 * ∑ i, (σ • ξ) i * ξ i = 1 / 2 * ∑ i, ξ i * (envCubeAhom h *ᵥ ξ) i := by
      rw [hA', Matrix.smul_mulVec, Matrix.one_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have e2 : ∑ i, (σ • ξ) i ^ 2 = σ ^ 2 * ∑ i, ξ i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1, e2] at h2
    refine h2.trans ?_
    calc K * (σ ^ 2 * ∑ i, ξ i ^ 2) * κ ^ T.scale
        ≤ K * (σ ^ 2 * ∑ i, ξ i ^ 2) * (3 : ℝ) ^ (-(β / 8 * m)) :=
          mul_le_mul_of_nonneg_left hrate (by positivity)
      _ ≤ K * ((c⁻¹) ^ 2 * ∑ i, ξ i ^ 2) * (3 : ℝ) ^ (-(β / 8 * m)) := by
          gcongr
      _ = K * (c⁻¹) ^ 2 * (∑ i, ξ i ^ 2) * (3 : ℝ) ^ (-(β / 8 * m)) := by ring
      _ ≤ Cm * (∑ i, ξ i ^ 2) * (3 : ℝ) ^ (-(β / 8 * m)) := by
          gcongr
          exact (le_max_right _ _).trans (le_max_left _ _)

end Rigidity.Conductance
