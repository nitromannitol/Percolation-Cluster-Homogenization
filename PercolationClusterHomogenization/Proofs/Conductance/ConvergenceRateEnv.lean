import PercolationClusterHomogenization.Proofs.Conductance.OmegaDecayIteration
import PercolationClusterHomogenization.Proofs.Conductance.TauIncrements
import PercolationClusterHomogenization.Proofs.Conductance.UniformNuLowerEnv
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrix
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic
import PercolationClusterHomogenization.Proofs.Conductance.Identification
import PercolationClusterHomogenization.Proofs.Cluster.GeneralConvergenceRate

/-!
# The rate of Proposition 5.2 in expectation from Lemma 5.9, with conductances

Assume the bound of Lemma 5.9 of Armstrong and Dario in the form
`D_n ≤ C₉ (σ₉ⁿ + ∑_{l ≤ n} ρ₉^{n-l} τ_l)` from the scale `N₉` on, with `σ₉, ρ₉ < 1`, for the
weighted quantities `envCubeOmegaD`, `envCubeTau` of an environment law `P₀` carried by
`{0} ∪ [λ, 1]` with `𝔭 > 𝔭_c(d)` (`SourceAssumptions`). Then, as in the unit file
`Cluster/GeneralConvergenceRate.lean`:

* the matrices `ā_{□_n}⁻¹` converge geometrically to their limit, which is `ā⁻¹`
  (`envCubeAhomInvLimit_eq_of_decay`, `exists_abs_envCubeAhomInvLimit_sub_le_of_decay`);
* `|E[-μ(□_n, q)] - (1/2) q · ā⁻¹ q| ≤ K |q|² lⁿ`
  (`exists_abs_envCubeMuMean_sub_le_of_decay`);
* `|E[ν(□_k, ξ)] - E[ν(□_{k+1}, ξ)]| ≤ B |ξ|² sᵏ` (`exists_abs_envCubeNuIncrement_le_of_decay`)
  and `|E[ν(□_n, ξ)] - (1/2) ξ · ā ξ| ≤ K |ξ|² lⁿ` (`exists_abs_envCubeNuMean_sub_le_of_decay`).

The hypothesis is the explicit decay of `envCubeOmegaD` in terms of `envCubeTau` (the form `h59` of
`envCubeMuLimit_eq_of_decay`); the proofs are those of the unit file, with the weighted inputs
`exists_envCubeTau_le_pow_of_decay`, `exists_abs_envCubeAhomInvFinite_sub_le`,
`exists_envCubeNuIncrement_le`, `exists_neg_le_envCubeNuIncrement`. The only constants are those
of these inputs (the `C` of the `ā⁻¹` rate, the `C_u`, `C_l` of the increments of `ν`) and the
explicit combinations of the unit proofs; no factor `λ⁻¹` is added here, it is inside the inputs.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Percolation
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The limit of `ā_{□_n}⁻¹` is `ā⁻¹`, from the bound of Lemma 5.9** (every dimension
`d ≥ 2`). -/
theorem envCubeAhomInvLimit_eq_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    envCubeAhomInvLimit h = (envCubeAhom h)⁻¹ := by
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  have hμ := envCubeMuLimit_eq_of_decay h hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 h59
  have hg : ∀ x : Fin d → ℝ, envCubeMuLimit h x =
      ∑ i, x i * (((1 / 2 : ℝ) • (envCubeAhom h)⁻¹) *ᵥ x) i := fun x => by
    rw [hμ x, Matrix.smul_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  ext i j
  change slopePolar (envCubeMuLimit h) i j = _
  rw [slopePolar_eq_add_of_eq_dotProduct _ hg, hA, inv_smul_one_eq hσ.ne']
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij),
      smul_eq_mul, mul_zero, add_zero]

/-- **Geometric convergence of `ā_{□_n}⁻¹` under the bound of Lemma 5.9, uniformly in the law**
(Armstrong and Dario, Step 4 of the proof of Lemma 5.10): `K`, `l`, `N` depend on
`C₉, σ₉, ρ₉, N₉` and `prob`, not on the law. -/
theorem exists_abs_envCubeAhomInvLimit_sub_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n, N ≤ n → ∀ i j : Fin d,
      |envCubeAhomInvLimit h i j - envCubeAhomInvFinite h n i j| ≤ K * l ^ n := by
  obtain ⟨Kτ, lτ, hlτ0, hlτ1, Nτ, hτ⟩ :=
    exists_envCubeTau_le_pow_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨C, hC, hclose⟩ := exists_abs_envCubeAhomInvFinite_sub_le_unif hd hpc
  set r := 1 / √(√(3 : ℝ)) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := one_div_sqrt_sqrt_three_lt_one
  set σ := max lτ r with hσdef
  have hσ1 : σ < 1 := max_lt hlτ1 hr1
  have hσ0 : 0 < σ := lt_of_lt_of_le hlτ0 (le_max_left _ _)
  have hlσ : lτ ≤ σ := le_max_left _ _
  have hrσ : r ≤ σ := le_max_right _ _
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ1
  set K₀ := max Kτ 0 with hK₀
  have hK₀0 : 0 ≤ K₀ := le_max_right _ _
  set B := C * (K₀ / (1 - σ) + 1) with hBdef
  refine ⟨B, σ, by positivity, hσ0, hσ1, Nτ, fun P₀ h hp h59 n hn i j => ?_⟩
  have hσn : 0 ≤ σ ^ n := pow_nonneg hσ0.le n
  have hbound : ∀ m, n ≤ m →
      |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j| ≤ B * σ ^ n := by
    intro m hm
    refine (hclose P₀ h hp n m hm i j).trans ?_
    have hT : ∑ k ∈ Finset.Ico n m, envCubeTau h k ≤ K₀ * (σ ^ n / (1 - σ)) := by
      calc ∑ k ∈ Finset.Ico n m, envCubeTau h k
          ≤ ∑ k ∈ Finset.Ico n m, K₀ * σ ^ k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' : n ≤ k := (Finset.mem_Ico.1 hk).1
            have a := hτ P₀ h hp h59 k (le_trans hn hk')
            have hl : 0 ≤ lτ ^ k := pow_nonneg hlτ0.le k
            calc envCubeTau h k ≤ Kτ * lτ ^ k := a
              _ ≤ K₀ * lτ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) hl
              _ ≤ K₀ * σ ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlτ0.le hlσ k) hK₀0
        _ = K₀ * ∑ k ∈ Finset.Ico n m, σ ^ k := by rw [Finset.mul_sum]
        _ ≤ K₀ * (σ ^ n / (1 - σ)) :=
            mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hσ0.le hσ1) hK₀0
    have hE : 1 / √(√((3 : ℝ) ^ n)) ≤ σ ^ n := by
      rw [one_div_sqrt_sqrt_three_pow]
      exact pow_le_pow_left₀ hr0 hrσ n
    have e : B * σ ^ n = C * (K₀ * (σ ^ n / (1 - σ)) + σ ^ n) := by
      rw [hBdef]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (add_le_add hT hE) hC
  have hlim : Tendsto (fun m => |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j|)
      atTop (𝓝 |envCubeAhomInvLimit h i j - envCubeAhomInvFinite h n i j|) :=
    ((tendsto_envCubeAhomInvFinite h i j).sub tendsto_const_nhds).abs
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨n, hbound⟩)

/-- **Geometric convergence of `ā_{□_n}⁻¹` under the bound of Lemma 5.9** (Armstrong and Dario,
Step 4 of the proof of Lemma 5.10, every dimension `d ≥ 2`), entrywise. -/
theorem exists_abs_envCubeAhomInvLimit_sub_le_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ i j : Fin d,
      |envCubeAhomInvLimit h i j - envCubeAhomInvFinite h n i j| ≤ K * l ^ n := by
  obtain ⟨K, l, hK, hl0, hl1, N, hN⟩ :=
    exists_abs_envCubeAhomInvLimit_sub_le_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hK, hl0, hl1, N, fun n hn i j => hN P₀ h rfl h59 n hn i j⟩


/-- **Geometric rate of `E[-μ(□_n, q)]` under the bound of Lemma 5.9, uniformly in the law**
(display (5.4) for `μ`, in expectation). -/
theorem exists_abs_envCubeMuMean_sub_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n, N ≤ n → ∀ q : Fin d → ℝ,
      |envCubeMuMean h n q - 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i| ≤
        K * (∑ i, q i ^ 2) * l ^ n := by
  obtain ⟨K, l, hK, hl0, hl1, N, hAI⟩ :=
    exists_abs_envCubeAhomInvLimit_sub_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1
      (N₉ := N₉)
  refine ⟨d * d * K / 2, l, by positivity, hl0, hl1, N, fun P₀ h hp h59 n hn q => ?_⟩
  have hμ := envCubeMuLimit_eq_of_decay h hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 h59
  rw [← hμ q]
  have hg : IsSlopeQuadratic fun x : Fin d → ℝ => envCubeMuMean h n x - envCubeMuLimit h x :=
    (isSlopeQuadratic_envCubeMuMean h n).sub (isSlopeQuadratic_envCubeMuLimit h)
  have hM : ∀ i j : Fin d,
      slopeMatrix (fun x : Fin d → ℝ => envCubeMuMean h n x - envCubeMuLimit h x) i j =
        (envCubeAhomInvFinite h n i j - envCubeAhomInvLimit h i j) / 2 := by
    intro i j
    simp only [slopeMatrix, slopePolar, envCubeAhomInvFinite, envCubeAhomInvLimit]
    ring
  have habs := hg.abs_le q
  beta_reduce at habs
  simp only [hM] at habs
  have hS : ∑ i : Fin d, ∑ j : Fin d,
      |(envCubeAhomInvFinite h n i j - envCubeAhomInvLimit h i j) / 2| ≤
        d * d * K / 2 * l ^ n := by
    have h1 : ∑ i : Fin d, ∑ j : Fin d,
        |(envCubeAhomInvFinite h n i j - envCubeAhomInvLimit h i j) / 2| ≤
        ∑ _i : Fin d, ∑ _j : Fin d, K * l ^ n / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_div, abs_two, abs_sub_comm]
      exact div_le_div_of_nonneg_right (hAI P₀ h hp h59 n hn i j) (by norm_num)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc |envCubeMuMean h n q - envCubeMuLimit h q|
      ≤ (∑ i : Fin d, ∑ j : Fin d,
          |(envCubeAhomInvFinite h n i j - envCubeAhomInvLimit h i j) / 2|) * ∑ i, q i ^ 2 :=
        habs
    _ ≤ d * d * K / 2 * l ^ n * ∑ i, q i ^ 2 := mul_le_mul_of_nonneg_right hS hq0
    _ = d * d * K / 2 * (∑ i, q i ^ 2) * l ^ n := by ring

/-- **Geometric rate of `E[-μ(□_n, q)]` under the bound of Lemma 5.9** (display (5.4) for `μ`,
in expectation, every dimension `d ≥ 2`): from some scale on,
`|E[-μ(□_n, q)] - (1/2) q · ā⁻¹ q| ≤ K |q|² lⁿ`. -/
theorem exists_abs_envCubeMuMean_sub_le_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ q : Fin d → ℝ,
      |envCubeMuMean h n q - 1 / 2 * ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i| ≤
        K * (∑ i, q i ^ 2) * l ^ n := by
  obtain ⟨K, l, hK, hl0, hl1, N, hN⟩ :=
    exists_abs_envCubeMuMean_sub_le_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hK, hl0, hl1, N, fun n hn q => hN P₀ h rfl h59 n hn q⟩


/-- **Geometric bound for the increments of `E[ν]` under the bound of Lemma 5.9, uniformly in the
law**: `|E[ν(□_k, ξ)] - E[ν(□_{k+1}, ξ)]| ≤ B |ξ|² σᵏ`, with `B`, `σ`, `N` chosen before the law. -/
theorem exists_abs_envCubeNuIncrement_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ B s : ℝ, 0 ≤ B ∧ 0 < s ∧ s < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ k, N ≤ k → ∀ ξ : Fin d → ℝ,
      |envCubeNuIncrement h k ξ| ≤ B * (∑ i, ξ i ^ 2) * s ^ k := by
  obtain ⟨Kτ, lτ, hlτ0, hlτ1, Nτ, hτ⟩ :=
    exists_envCubeTau_le_pow_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨σlo, σhi, hσlo, hσb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  obtain ⟨Cu, hCu, hup⟩ := exists_envCubeNuIncrement_le_unif hd hpc
  obtain ⟨Cl, hCl, hlow⟩ := exists_neg_le_envCubeNuIncrement_unif hd hpc
  set r := 1 / √(3 : ℝ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have h : 1 < √(3 : ℝ) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hrdef, div_lt_one (by linarith)]
    exact h
  set s := max lτ r with hsdef
  have hs1 : s < 1 := max_lt hlτ1 hr1
  have hs0 : 0 < s := lt_of_lt_of_le hlτ0 (le_max_left _ _)
  have hls : lτ ≤ s := le_max_left _ _
  have hrs : r ≤ s := le_max_right _ _
  set K₀ := max Kτ 0 with hK₀
  have hK₀0 : 0 ≤ K₀ := le_max_right _ _
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ, σ' = max σhi 0 := ⟨_, rfl⟩
  have hσ'0 : 0 ≤ σ' := by rw [hσ']; exact le_max_right _ _
  set B := d * σ' ^ 2 * (K₀ + Cu) + Cl * d with hBdef
  refine ⟨B, s, by positivity, hs0, hs1, Nτ, fun P₀ h hp h59 k hk ξ => ?_⟩
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  have hσσ : σ ^ 2 ≤ σ' ^ 2 :=
    pow_le_pow_left₀ hσ.le (((hσb P₀ h hp σ hA).2).trans (by rw [hσ']; exact le_max_left _ _)) 2
  have hsk : 0 ≤ s ^ k := pow_nonneg hs0.le k
  have hrk : 1 / √3 ^ k ≤ s ^ k := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hrs k
  have hξ0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the upper bound, at the slope `ā⁻¹ (ā ξ) = ξ`
  have hu := hup P₀ h hp k (envCubeAhom h *ᵥ ξ)
  have hAξ : (envCubeAhom h)⁻¹ *ᵥ (envCubeAhom h *ᵥ ξ) = ξ := by
    rw [hA, inv_smul_one_eq hσ.ne', Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  rw [hAξ] at hu
  have hsq : ∑ i, (envCubeAhom h *ᵥ ξ) i ^ 2 = σ ^ 2 * ∑ i, ξ i ^ 2 := by
    rw [hA, Matrix.smul_mulVec, Matrix.one_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  rw [hsq] at hu
  have hτk : envCubeNuTau h k ≤ K₀ * s ^ k := by
    have a := hτ P₀ h hp h59 k hk
    have b : envCubeNuTau h k ≤ envCubeTau h k :=
      le_add_of_nonneg_left (envCubeMuTau_nonneg h k)
    have hl : 0 ≤ lτ ^ k := pow_nonneg hlτ0.le k
    have c1 : Kτ * lτ ^ k ≤ K₀ * s ^ k :=
      calc Kτ * lτ ^ k ≤ K₀ * lτ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) hl
        _ ≤ K₀ * s ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlτ0.le hls k) hK₀0
    linarith
  have hCk : Cu / √3 ^ k ≤ Cu * s ^ k := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hrk hCu
  have hup' : envCubeNuIncrement h k ξ ≤ d * σ ^ 2 * (K₀ + Cu) * (∑ i, ξ i ^ 2) * s ^ k := by
    have h1 : envCubeNuTau h k + Cu / √3 ^ k ≤ (K₀ + Cu) * s ^ k := by linarith
    have h2 : (0 : ℝ) ≤ d * (σ ^ 2 * ∑ i, ξ i ^ 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have e : d * σ ^ 2 * (K₀ + Cu) * (∑ i, ξ i ^ 2) * s ^ k =
        d * (σ ^ 2 * ∑ i, ξ i ^ 2) * ((K₀ + Cu) * s ^ k) := by ring
    rw [e]
    linarith
  -- the lower bound
  have hl := hlow P₀ h hp k ξ
  have hlo : -(Cl * d * (∑ i, ξ i ^ 2) * s ^ k) ≤ envCubeNuIncrement h k ξ := by
    have h1 := mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul ξ) hCl
    have h2 : Cl * (∑ i, |ξ i|) ^ 2 / √3 ^ k ≤ Cl * (d * ∑ i, ξ i ^ 2) * s ^ k := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h1 hrk (by positivity) (by positivity)
    have e : Cl * (d * ∑ i, ξ i ^ 2) * s ^ k = Cl * d * (∑ i, ξ i ^ 2) * s ^ k := by ring
    linarith
  have hB1 : 0 ≤ d * σ ^ 2 * (K₀ + Cu) * (∑ i, ξ i ^ 2) * s ^ k := by positivity
  have hB3 : d * σ ^ 2 * (K₀ + Cu) * (∑ i, ξ i ^ 2) * s ^ k ≤
      d * σ' ^ 2 * (K₀ + Cu) * (∑ i, ξ i ^ 2) * s ^ k := by gcongr
  have hB2 : 0 ≤ Cl * d * (∑ i, ξ i ^ 2) * s ^ k := by positivity
  have e : B * (∑ i, ξ i ^ 2) * s ^ k = d * σ' ^ 2 * (K₀ + Cu) * (∑ i, ξ i ^ 2) * s ^ k +
      Cl * d * (∑ i, ξ i ^ 2) * s ^ k := by
    rw [hBdef]
    ring
  rw [abs_le, e]
  constructor <;> linarith

/-- **Geometric bound for the increments of `E[ν]` under the bound of Lemma 5.9** (every
dimension `d ≥ 2`): from some scale on, `|E[ν(□_k, ξ)] - E[ν(□_{k+1}, ξ)]| ≤ B |ξ|² σᵏ`. -/
theorem exists_abs_envCubeNuIncrement_le_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ B s : ℝ, 0 ≤ B ∧ 0 < s ∧ s < 1 ∧ ∃ N : ℕ, ∀ k, N ≤ k → ∀ ξ : Fin d → ℝ,
      |envCubeNuIncrement h k ξ| ≤ B * (∑ i, ξ i ^ 2) * s ^ k := by
  obtain ⟨B, s, hB, hs0, hs1, N, hN⟩ :=
    exists_abs_envCubeNuIncrement_le_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨B, s, hB, hs0, hs1, N, fun k hk ξ => hN P₀ h rfl h59 k hk ξ⟩


/-- **Geometric rate of `E[ν(□_n, ξ)]` under the bound of Lemma 5.9, uniformly in the law**
(display (5.4) for `ν`, in expectation). -/
theorem exists_abs_envCubeNuMean_sub_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n, N ≤ n → ∀ ξ : Fin d → ℝ,
      |envCubeNuMean h n ξ - 1 / 2 * ∑ i, ξ i * (envCubeAhom h *ᵥ ξ) i| ≤
        K * (∑ i, ξ i ^ 2) * l ^ n := by
  obtain ⟨B, s, hB, hs0, hs1, N, hNI⟩ :=
    exists_abs_envCubeNuIncrement_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  refine ⟨B / (1 - s), s, div_nonneg hB h1s.le, hs0, hs1, N, fun P₀ h hp h59 n hn ξ => ?_⟩
  have hlim := tendsto_envCubeNuLimit h ξ
  have hL : envCubeNuLimit h ξ = 1 / 2 * ∑ i, ξ i * (envCubeAhom h *ᵥ ξ) i := by
    rw [envCubeNuLimit_eq_envCubeAhom h]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hL] at hlim
  have hξ0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := abs_sub_lim_le_of_abs_sub_succ_le hlim (mul_nonneg hB hξ0) hs0.le hs1
    (fun k hk => by
      have := hNI P₀ h hp h59 k hk ξ
      unfold envCubeNuIncrement at this
      exact this) hn
  refine hb.trans (le_of_eq ?_)
  field_simp


/-- **Geometric rate of `E[ν(□_n, ξ)]` under the bound of Lemma 5.9** (display (5.4) for `ν`, in
expectation, every dimension `d ≥ 2`): from some scale on,
`|E[ν(□_n, ξ)] - (1/2) ξ · ā ξ| ≤ K |ξ|² lⁿ`. -/
theorem exists_abs_envCubeNuMean_sub_le_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ ξ : Fin d → ℝ,
      |envCubeNuMean h n ξ - 1 / 2 * ∑ i, ξ i * (envCubeAhom h *ᵥ ξ) i| ≤
        K * (∑ i, ξ i ^ 2) * l ^ n := by
  obtain ⟨K, l, hK, hl0, hl1, N, hN⟩ :=
    exists_abs_envCubeNuMean_sub_le_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hK, hl0, hl1, N, fun n hn ξ => hN P₀ h rfl h59 n hn ξ⟩

end Rigidity.Conductance
