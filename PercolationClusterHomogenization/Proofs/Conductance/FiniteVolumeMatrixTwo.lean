import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrix

/-!
# The limit of the finite-volume inverse matrices, with conductances

The limit `envCubeAhomInvLimit` of `ā_{□_n}⁻¹` and the uniform bounds on `ā_{□_n}⁻¹` of display
(5.22) of Armstrong and Dario (AD18.tex Section 5), the second half of `FiniteVolumeMatrix`, split
off for length.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The limit of the matrices `ā_{□_n}⁻¹`: the polarization matrix of `q ↦ lim_n E[-μ(□_n, q)]`. -/
noncomputable def envCubeAhomInvLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => slopePolar (envCubeMuLimit h) i j

theorem tendsto_envCubeAhomInvFinite [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (i j : Fin d) :
    Tendsto (fun n => envCubeAhomInvFinite h n i j) atTop (𝓝 (envCubeAhomInvLimit h i j)) := by
  simp only [envCubeAhomInvFinite, envCubeAhomInvLimit, slopePolar]
  exact ((tendsto_envCubeMuLimit h _).sub (tendsto_envCubeMuLimit h _)).sub
    (tendsto_envCubeMuLimit h _)

/-- **The rate of `ā_{□_n}⁻¹`** (display (5.24) with `m → ∞`): every
entry of `lim ā_{□_m}⁻¹ - ā_{□_n}⁻¹` is at most `C (∑_{k ≥ n} τ_k + 3^{-n/4})`. -/
theorem exists_abs_envCubeAhomInvLimit_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i j : Fin d),
      |envCubeAhomInvLimit h i j - envCubeAhomInvFinite h n i j| ≤
        C * (∑' k, envCubeTau h (k + n) + 1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨C, hC, hh⟩ := exists_abs_envCubeAhomInvFinite_sub_le h
  refine ⟨C, hC, fun n i j => ?_⟩
  have hs : Summable fun k => envCubeTau h (k + n) :=
    (summable_nat_add_iff n).2 (summable_envCubeTau h)
  have hbound : ∀ m, n ≤ m → |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j| ≤
      C * (∑' k, envCubeTau h (k + n) + 1 / √(√((3 : ℝ) ^ n))) := by
    intro m hnm
    refine (hh n m hnm i j).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (m - n), envCubeTau h (n + k)
        = ∑ k ∈ Finset.range (m - n), envCubeTau h (k + n) :=
          Finset.sum_congr rfl fun k _ => by rw [add_comm]
      _ ≤ ∑' k, envCubeTau h (k + n) :=
          hs.sum_le_tsum _ fun k _ => envCubeTau_nonneg h _
  have ht : Tendsto (fun m => |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j|) atTop
      (𝓝 |envCubeAhomInvLimit h i j - envCubeAhomInvFinite h n i j|) :=
    ((tendsto_envCubeAhomInvFinite h i j).sub_const _).abs
  exact le_of_tendsto ht (eventually_atTop.2 ⟨n, hbound⟩)

/-- `q ↦ lim E[-μ(□_n, q)]` is quadratic, with matrix `(1/2) lim ā_{□_n}⁻¹`. -/
theorem isSlopeQuadratic_envCubeMuLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : IsSlopeQuadratic (envCubeMuLimit h) := by
  intro q
  have e : (fun n => envCubeMuMean h n q) = fun n =>
      1 / 2 * ∑ i, ∑ j, q i * q j * envCubeAhomInvFinite h n i j :=
    funext fun n => isSlopeQuadratic_envCubeMuMean h n q
  have hh : Tendsto (fun n => envCubeMuMean h n q) atTop
      (𝓝 (1 / 2 * ∑ i, ∑ j, q i * q j * envCubeAhomInvLimit h i j)) := by
    rw [e]
    exact Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      Tendsto.const_mul _ (tendsto_envCubeAhomInvFinite h i j))
  exact tendsto_nhds_unique (tendsto_envCubeMuLimit h q) hh

/-- **Display (5.22)**: from some scale on,
`c |q|² ≤ (1/2) q · ā_{□_n}⁻¹ q ≤ C |q|²`. -/
theorem exists_envCubeAhomInvFinite_bounds [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ q : Fin d → ℝ,
      c * ∑ i, q i ^ 2 ≤ 1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i ∧
        1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i ≤ C * ∑ i, q i ^ 2 := by
  obtain ⟨c, C, hc, hC, hlim⟩ := exists_envCubeMuLimit_two_sided h
  obtain ⟨C₀, hC₀, hup⟩ := exists_lintegral_neg_envCubeMu_le h
  have hT : Tendsto (fun n => ∑ i, ∑ j,
      |(envCubeAhomInvFinite h n i j - envCubeAhomInvLimit h i j) / 2|) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
        (((tendsto_envCubeAhomInvFinite h i j).sub_const (envCubeAhomInvLimit h i j)).div_const
          2).abs
    simpa using hh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < c / 2)))
  refine ⟨c / 2, C₀ * d, by positivity, by positivity, N, fun n hn q => ?_⟩
  rw [half_sum_mul_envCubeAhomInvFinite_eq h n q]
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
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have h1 := (hlim q).1
    have h2 : |envCubeMuMean h n q - envCubeMuLimit h q| ≤ c / 2 * ∑ i, q i ^ 2 :=
      habs.trans (mul_le_mul_of_nonneg_right (hN n hn).le hq0)
    rw [abs_le] at h2
    linarith [h2.1]
  · have h1 : envCubeMuMean h n q ≤ C₀ * (∑ i, |q i|) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hup ⟨n, 0⟩ q)
    have h2 := sq_sum_abs_le_card_mul q
    have := mul_le_mul_of_nonneg_left h2 hC₀
    nlinarith

end Rigidity.Conductance
