import PercolationClusterHomogenization.Proofs.Conductance.UniformMatrixEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaIterationUnifEnv

/-!
# Uniform bounds on `D_n` and on the early part of `τ` with conductances

The inputs of `exists_le_mul_pow_of_omega_iteration_of_ge_unif` that are not constants of the
iteration, with the constants chosen from `d`, `λ`, a fixed `prob : unitInterval` with
`criticalProbability d < prob` and `2 ≤ d` before the law `P₀` (carried by `{0} ∪ [λ, 1]`, with
`openProbability P₀ = prob`) is given:

* `abs_envCubeOmegaD_le_unif`: `|D_n| ≤ M₀` for `n ≥ N`. If `y = ā_{□_n} eᵢ` then
  `ā_{□_n}⁻¹ y = eᵢ`, so the lower bound of (5.22) gives `c |y|² ≤ yᵢ / 2`, hence
  `0 ≤ yᵢ ≤ 1 / (2 c)` and `|y|² ≤ 1 / (4 c²)`; with `0 ≤ E[ν(□_n, eᵢ)] ≤ d` and
  `0 ≤ E[-μ(□_n, y)] ≤ C |y|₁²` this bounds
  every summand of `D_n`.
* `sum_geom_envCubeTau_le_unif`: `∑_{l<N} ρ^{N-l} τ_l ≤ T₀` for `0 ≤ ρ ≤ 1`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- If `A Ā = 1` and `c |q|² ≤ (1/2) q · A q`, then `y = Ā eᵢ` satisfies `0 ≤ yᵢ ≤ 1 / (2 c)` and
`|y|² ≤ 1 / (4 c²)`. -/
theorem mulVec_single_bounds {A B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ q : Fin d → ℝ, c * ∑ i, q i ^ 2 ≤ 1 / 2 * ∑ i, q i * (A *ᵥ q) i)
    (hinv : A * B = 1) (i : Fin d) :
    0 ≤ (B *ᵥ Pi.single i 1) i ∧ (B *ᵥ Pi.single i 1) i ≤ 1 / (2 * c) ∧
      ∑ j, (B *ᵥ Pi.single i 1) j ^ 2 ≤ 1 / (4 * c ^ 2) := by
  set y := B *ᵥ (Pi.single i 1 : Fin d → ℝ) with hy
  have hAy : A *ᵥ y = Pi.single i 1 := by rw [hy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have h1 := hlow y
  rw [hAy] at h1
  have e : ∑ j, y j * (Pi.single i 1 : Fin d → ℝ) j = y i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  rw [e] at h1
  set S := ∑ j, y j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hyS : y i ^ 2 ≤ S := Finset.single_le_sum (f := fun j => y j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hy0 : 0 ≤ y i := by nlinarith
  have hyc : y i ≤ 1 / (2 * c) := by
    by_contra hcon
    push Not at hcon
    have h2 : 1 < y i * (2 * c) := (div_lt_iff₀ (by positivity)).1 hcon
    have hypos : 0 < y i := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have h4 : c * y i ^ 2 ≤ 1 / 2 * y i := (mul_le_mul_of_nonneg_left hyS hc.le).trans h1
    have h5 := mul_lt_mul_of_pos_left h2 hypos
    nlinarith
  refine ⟨hy0, hyc, ?_⟩
  have h3 : S ≤ y i / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc S ≤ y i / (2 * c) := h3
    _ ≤ 1 / (2 * c) / (2 * c) := div_le_div_of_nonneg_right hyc (by positivity)
    _ = 1 / (4 * c ^ 2) := by field_simp; ring

/-- **A uniform bound on `D_n`** (proof of Lemma 5.10): `|D_n| ≤ M₀` for `n ≥ N`, with `M₀` and `N`
chosen before `P₀`. -/
theorem abs_envCubeOmegaD_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → |envCubeOmegaD h n| ≤ M₀ := by
  obtain ⟨c, C, hc, -, N₁, hN₁⟩ := exists_envCubeAhomInvFinite_bounds_unif hd hpc
  obtain ⟨N₂, hN₂⟩ := exists_envCubeAhomInvFinite_mul_envCubeAhomFinite_unif hd hpc
  obtain ⟨Cm, hCm, hmean⟩ := exists_envCubeMuMean_le_unif hd hpc
  set T : ℝ := d + Cm * (d * (1 / (4 * c ^ 2))) + 1 / (2 * c) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨d * T, by positivity, max N₁ N₂, fun P₀ h hp n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hlow : ∀ q : Fin d → ℝ, c * ∑ i, q i ^ 2 ≤
      1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i := fun q => (hN₁ P₀ h hp n hn1 q).1
  have hinv := (hN₂ P₀ h hp n hn2).1
  have hterm : ∀ i : Fin d, |envCubeNuMean h n (Pi.single i 1) +
      envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
      (envCubeAhomFinite h n *ᵥ Pi.single i 1) i| ≤ T := by
    intro i
    obtain ⟨a1, a2, a3⟩ := mulVec_single_bounds hc hlow hinv i
    set y := envCubeAhomFinite h n *ᵥ (Pi.single i 1 : Fin d → ℝ) with hy
    have hν0 : 0 ≤ envCubeNuMean h n (Pi.single i 1) :=
      integral_nonneg fun a => envCubeNu_nonneg a _ _
    have hν1 := envCubeNuMean_le h n (Pi.single i 1)
    rw [sum_abs_single_eq, one_pow, mul_one] at hν1
    obtain ⟨hm0, hm1⟩ := hmean P₀ h hp n y
    have hy1 := sq_sum_abs_le_card_mul y
    have hm2 : envCubeMuMean h n y ≤ Cm * (d * (1 / (4 * c ^ 2))) :=
      hm1.trans (mul_le_mul_of_nonneg_left (hy1.trans (mul_le_mul_of_nonneg_left a3
        (by positivity))) hCm)
    rw [abs_le]
    constructor <;> rw [hT] <;> linarith
  rw [envCubeOmegaD]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  simp

/-- **The early part of `τ` weighted by `ρ^{N-l}` is bounded, uniformly in the law** (proof of Lemma
5.10). -/
theorem sum_geom_envCubeTau_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ T₀ : ℝ, ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ N : ℕ,
      ∑ l ∈ Finset.range N, ρ ^ (N - l) * envCubeTau h l ≤ T₀ := by
  obtain ⟨T₀, hT⟩ := envCubeTau_sum_le_unif hd hpc
  refine ⟨T₀, fun P₀ h hp N => ?_⟩
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hT P₀ h hp N)
  have := pow_le_one₀ hρ0 hρ1 (n := N - l)
  calc ρ ^ (N - l) * envCubeTau h l ≤ 1 * envCubeTau h l :=
        mul_le_mul_of_nonneg_right this (envCubeTau_nonneg h l)
    _ = _ := one_mul _

end Rigidity.Conductance
