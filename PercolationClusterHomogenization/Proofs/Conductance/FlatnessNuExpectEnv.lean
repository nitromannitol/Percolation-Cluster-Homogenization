import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuMeasurableEnv
import PercolationClusterHomogenization.Proofs.Conductance.RestrictQuadCoarsenEnv
import PercolationClusterHomogenization.Proofs.Conductance.TauIncrements
import PercolationClusterHomogenization.Proofs.Conductance.TauIncrementsTwo
import PercolationClusterHomogenization.Proofs.Cluster.GeneralFlatnessNuExpect

/-!
# Display (5.33) of Armstrong and Dario with conductances: flatness of `ν` in expectation

The weighted version of `exists_lintegral_cubeNuFlatness_le` of
`Proofs/Cluster/GeneralFlatnessNuExpect.lean`. Let `ā = envCubeAhom h`, `ξ = ā⁻¹ q`,
`v = envCubeNuSolution a □_{n+1} ξ` and `w = [v]_𝒫`. The expectation, under the environment law,
of the pointwise bound `exists_envCubeNuFlatness_le_pointwise` with `c_k = ξ` and the coarse scale
`n₀ = ⌈(n + 1)/2⌉` (or `n₀ = n + 1` for the cubes of scale less than `4d`) is bounded with the
three weighted inputs

* the energy of the coarsened maximizer (`exists_lintegral_coarse_envCubeNuSolution_le`, exponent
  `2d`),
* Lemma 5.5 for `ν` (`exists_lintegral_envCubeNuRestrictError_le`),
* display (4.26) in `L²` (`exists_lintegral_envCubeNuGradAvg_sub_le`),

the measurability of `FlatnessNuMeasurableEnv.lean`, and the unit arithmetic
(`cubeNuFlatness_arith`, `lintegral_ofReal_le_of_le`, `lintegral_ofReal_avg_le`), which does not
involve the conductances. The conductances change only the constants hidden in the three inputs.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The scale `n₀` of the multiscale decomposition** in the proof of Lemma 5.8 (`n₀ = n + 1`
below `4d`, `n₀ = ⌈(n + 1)/2⌉` above). -/
theorem exists_flatness_scales (d n : ℕ) :
    ∃ n₀ : ℕ, n + 1 ≤ 2 * n₀ ∧ n₀ ≤ n + 1 ∧
      (∀ k, n₀ ≤ k → k < n + 1 → 2 * d ≤ k ∧ n + 1 ≤ 2 * k) ∧
      4 * (2 * n₀) + 2 * (n + 1) ≤ 12 + 12 * d + 7 * n := by
  by_cases h : n + 1 < 4 * d
  · exact ⟨n + 1, by omega, le_rfl, fun k h1 h2 => by omega, by omega⟩
  · exact ⟨(n + 2) / 2, by omega, by omega, fun k h1 h2 => by omega, by omega⟩

/-- **Display (5.33), uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeNuFlatness_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n : ℕ) (q : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (cubeFlatnessError ⟨n + 1, 0⟩
          (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩
            (envCubeNuSolution a ⟨n + 1, 0⟩ ((envCubeAhom h)⁻¹ *ᵥ q))
              (partitionAnchor (openEdges a) x))
          ((envCubeAhom h)⁻¹ *ᵥ q)) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (9 : ℝ) ^ n *
          ((3 : ℝ) ^ (-(n : ℝ) / 4) +
            ((3 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * envCubeTau h k)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨CE, hCE, hEn⟩ := exists_lintegral_coarse_envCubeNuSolution_le_unif hd hpc (a := 2 * d)
    (by omega)
  obtain ⟨C55, hC55, h55⟩ := exists_lintegral_envCubeNuRestrictError_le_unif hd hpc
  obtain ⟨CB, hCB, hB⟩ := exists_lintegral_envCubeNuGradAvg_sub_le_unif hd hpc
  obtain ⟨CM, hCM, hpw⟩ := exists_envCubeNuFlatness_le_pointwise (d := d) (lam := lam)
  obtain ⟨σlo, σhi, hσlo, hσb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  set K : ℝ := (d / σlo) ^ 2 * d with hK
  have hK0 : 0 ≤ K := by positivity
  set L : ℝ := 27 * 3 ^ (3 * d) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨CM * (CE + 1) * K * L + 9 * (3 * CM * (C55 + CB * K) + CM * K), by positivity,
    fun P₀ h hp n q => ?_⟩
  subst hp
  have hEn := hEn P₀ h rfl
  have h55 := h55 P₀ h rfl
  have hB := hB P₀ h rfl
  set B := (envCubeAhom h)⁻¹ with hBdef
  set SB := ∑ i, ∑ j, |B i j| with hSB
  have hSB0 : 0 ≤ SB := by positivity
  have hSBle : SB ≤ d / σlo :=
    sum_sum_abs_envCubeAhom_inv_le h hσlo (fun σ hσ => (hσb P₀ h rfl σ hσ).1)
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hU
  set ξ := B *ᵥ q with hξ
  set Q := ∑ i, q i ^ 2 with hQdef
  set Ξ₁ := (∑ i, |ξ i|) ^ 2 with hΞ₁def
  set Ξ₂ := ∑ i, ξ i ^ 2 with hΞ₂def
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hΞ₁0 : 0 ≤ Ξ₁ := sq_nonneg _
  have hΞ₂0 : 0 ≤ Ξ₂ := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
  have hΞ₂₁ : Ξ₂ ≤ Ξ₁ := sum_sq_le_sq_sum_abs_vec ξ
  have hΞ₁K : Ξ₁ ≤ K * Q := by
    have h1 := sum_abs_mulVec_le B q
    have h2 := sq_sum_abs_le_card_mul q
    have h3 : (0 : ℝ) ≤ ∑ i, |ξ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    calc Ξ₁ ≤ (SB * ∑ i, |q i|) ^ 2 := pow_le_pow_left₀ h3 h1 2
      _ = SB ^ 2 * (∑ i, |q i|) ^ 2 := by ring
      _ ≤ SB ^ 2 * (d * Q) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ K * Q := by
          rw [hK]
          have hs2 : SB ^ 2 ≤ (d / σlo) ^ 2 := pow_le_pow_left₀ hSB0 hSBle 2
          have h0 : 0 ≤ (d : ℝ) * Q := by positivity
          nlinarith [mul_nonneg (sub_nonneg.2 hs2) h0]
  obtain ⟨n₀, hn₀a, hn₀m, hks, hn₀E⟩ := exists_flatness_scales d n
  have hn₀2 : ((n + 1 : ℕ) : ℝ) / 2 ≤ n₀ := by
    have : ((n + 1 : ℕ) : ℝ) ≤ ((2 * n₀ : ℕ) : ℝ) := by exact_mod_cast hn₀a
    push_cast at this ⊢
    linarith
  set s := Finset.Ico n₀ (n + 1) with hs
  have hvol : U.latticeVolume = ((3 : ℝ) ^ (n + 1)) ^ d := rfl
  have hvol0 := U.latticeVolume_pos
  have hvne : U.latticeVolume ≠ 0 := hvol0.ne'
  have I₀ : ∫⁻ a, ENNReal.ofReal (cubeCoarseEnergy (openEdges a) U (envCubeNuSolution a U ξ)) ∂μ ≤
      ENNReal.ofReal (CE * Ξ₁ * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
    have hpt : ∀ a : Environment d lam,
        ENNReal.ofReal (cubeCoarseEnergy (openEdges a) U (envCubeNuSolution a U ξ)) =
        ENNReal.ofReal U.latticeVolume⁻¹ * ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
            (fun x => cubeExtend (openEdges a) U (envCubeNuSolution a U ξ)
              (partitionAnchor (openEdges a) x)) x ^ 2) := by
      intro a
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hvol0.le), cubeCoarseEnergy]
      congr 2
      exact Finset.sum_congr rfl fun x _ => gradNormSq_eq_gradNormIn_sq_general _ _ x
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal U.latticeVolume⁻¹ * ∫⁻ a, ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
            (fun x => cubeExtend (openEdges a) U (envCubeNuSolution a U ξ)
              (partitionAnchor (openEdges a) x)) x ^ 2) ∂μ
        ≤ ENNReal.ofReal U.latticeVolume⁻¹ * ENNReal.ofReal (CE * Ξ₁ * U.latticeVolume *
            U.latticeVolume ^ (1 / ((2 * d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hEn U ξ) zero_le
      _ = ENNReal.ofReal (CE * Ξ₁ * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hvol0.le)]
          congr 1
          have hr : U.latticeVolume ^ (1 / ((2 * d : ℕ) : ℝ)) =
              (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
            rw [hvol]
            exact three_pow_pow_rpow_inv_two_mul hd0 (n + 1)
          rw [hr, show U.latticeVolume⁻¹ * (CE * Ξ₁ * U.latticeVolume *
              (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) = CE * Ξ₁ * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) *
              (U.latticeVolume⁻¹ * U.latticeVolume) by ring, inv_mul_cancel₀ hvne, mul_one]
  have If : ∀ k ∈ s, ∫⁻ a, ENNReal.ofReal (envCubeNuRestrictError a U k ξ) ∂μ ≤
      ENNReal.ofReal (C55 * Q * (∑ l ∈ Finset.Ico k (n + 1), envCubeTau h l +
        (3 : ℝ) ^ (-(k : ℝ) / 4))) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨h3, h4⟩ := hks k h1 h2
    rw [three_rpow_neg_div_four_eq]
    exact h55 k (n + 1) q h3 h2 h4
  have hne : ∀ k ≤ n + 1, (U.subcubesAt k).Nonempty := fun k hk => by
    rw [← Finset.card_pos, hU, card_subcubesAt_eq_general hk,
      Rigidity.Proofs.Multiscale.card_centers hk]
    positivity
  have Ig : ∀ k ∈ s, ∫⁻ a, ENNReal.ofReal ((((U.subcubesAt k).card : ℝ))⁻¹ *
      ∑ V ∈ U.subcubesAt k, ∑ j : Fin d, (envCubeNuGradAvg a V ξ j - ξ j) ^ 2) ∂μ ≤
      ENNReal.ofReal (CB * Ξ₁ / 3 ^ k) := by
    intro k hk
    refine lintegral_ofReal_avg_le (hne k (Finset.mem_Ico.1 hk).2.le)
      (fun V _ a => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (fun V _ => Finset.aemeasurable_fun_sum _ fun j _ =>
        ((aemeasurable_envCubeNuGradAvg hd0 V ξ j).sub_const _).pow_const 2) fun V hV => ?_
    have h := hB V ξ
    rw [TriadicCube.scale_of_mem_subcubesAt hV] at h
    exact h
  have hf : ∀ k ∈ s, ∀ a : Environment d lam, 0 ≤ envCubeNuRestrictError a U k ξ := fun k _ a =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg : ∀ k ∈ s, ∀ a : Environment d lam, 0 ≤ (((U.subcubesAt k).card : ℝ))⁻¹ *
      ∑ V ∈ U.subcubesAt k, ∑ j : Fin d, (envCubeNuGradAvg a V ξ j - ξ j) ^ 2 := fun k _ a =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have mf : ∀ k ∈ s, AEMeasurable (fun a => envCubeNuRestrictError a U k ξ) μ := fun k hk =>
    aemeasurable_envCubeNuRestrictError hd0 (show k ≤ n + 1 from (Finset.mem_Ico.1 hk).2.le) ξ
  have mg : ∀ k ∈ s, AEMeasurable (fun a => (((U.subcubesAt k).card : ℝ))⁻¹ *
      ∑ V ∈ U.subcubesAt k, ∑ j : Fin d, (envCubeNuGradAvg a V ξ j - ξ j) ^ 2) μ := fun k _ =>
    (Finset.aemeasurable_fun_sum _ fun V _ => Finset.aemeasurable_fun_sum _ fun j _ =>
      ((aemeasurable_envCubeNuGradAvg hd0 V ξ j).sub_const _).pow_const 2).const_mul _
  have hmain := lintegral_ofReal_le_of_le (μ := μ)
    (X := fun a => cubeFlatnessError U (fun x => cubeExtend (openEdges a) U
      (envCubeNuSolution a U ξ) (partitionAnchor (openEdges a) x)) ξ)
    (f₀ := fun a => cubeCoarseEnergy (openEdges a) U (envCubeNuSolution a U ξ))
    (f := fun k a => envCubeNuRestrictError a U k ξ)
    (g := fun k a => (((U.subcubesAt k).card : ℝ))⁻¹ *
      ∑ V ∈ U.subcubesAt k, ∑ j : Fin d, (envCubeNuGradAvg a V ξ j - ξ j) ^ 2)
    (s := s) (a₀ := CM * (3 : ℝ) ^ (2 * n₀))
    (a := fun k => 3 * CM * (3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ k)
    (c₀ := CM * (3 : ℝ) ^ (2 * n₀) * Ξ₂ + ∑ k ∈ s, CM * (3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ k *
      (3 * ∑ j : Fin d, (ξ j - ξ j) ^ 2 + (((3 : ℝ) ^ k) ^ 2)⁻¹ * Ξ₂))
    (b₀ := CE * Ξ₁ * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
    (bf := fun k => C55 * Q * (∑ l ∈ Finset.Ico k (n + 1), envCubeTau h l +
      (3 : ℝ) ^ (-(k : ℝ) / 4)))
    (bg := fun k => CB * Ξ₁ / 3 ^ k)
    (by positivity) (fun k _ => by positivity) (by positivity)
    (fun a => cubeCoarseEnergy_nonneg _ _) hf hg
    (aemeasurable_cubeCoarseEnergy_envCubeNuSolution hd0 U ξ) mf mg
    (fun a => hpw (n + 1) n₀ hn₀2 hn₀m a ξ ξ (fun _ => ξ)) I₀ If Ig (by positivity)
    (fun k _ => mul_nonneg (mul_nonneg hC55 hQ0)
      (add_nonneg (Finset.sum_nonneg fun l _ => envCubeTau_nonneg h l) (by positivity)))
    (fun k _ => by positivity)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  exact cubeNuFlatness_arith (τ := envCubeTau h) (envCubeTau_nonneg h) hCM hCE hC55 hCB hK0
    hL0 hQ0 hΞ₂0 hΞ₂₁ hΞ₁K (three_pow_mul_rpow_le_of_le hn₀E)
    (Zc := fun _ => ∑ j : Fin d, (ξ j - ξ j) ^ 2) fun k => by simp

/-- **Display (5.33) of Armstrong and Dario** (Lemma 5.8 for `ν`), in every dimension `d ≥ 2`, at
the slopes `ā⁻¹ q`, with conductances: the expected mean square deviation of
`[v(·, □_{n+1}, ā⁻¹ q)]_𝒫` from the affine function of slope `ā⁻¹ q` under the environment law is at
most `C |q|² 9^n (3^{-n/4} + 3^{-n} ∑_{k ≤ n} 3^k τ_k)`, with `ā = envCubeAhom h` and
`τ_k = envCubeTau h k`. The statement and the shape of the constant are those of the unit
statement; the constant depends on `λ` through the three inputs (the energy of the coarsened
maximizer, Lemma 5.5 and display (4.26)) and the bound `K = d (∑ |ā⁻¹ᵢⱼ|)²` of the slopes. -/
theorem exists_lintegral_envCubeNuFlatness_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (q : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (cubeFlatnessError ⟨n + 1, 0⟩
          (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩
            (envCubeNuSolution a ⟨n + 1, 0⟩ ((envCubeAhom h)⁻¹ *ᵥ q))
              (partitionAnchor (openEdges a) x))
          ((envCubeAhom h)⁻¹ *ᵥ q)) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (9 : ℝ) ^ n *
          ((3 : ℝ) ^ (-(n : ℝ) / 4) +
            ((3 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * envCubeTau h k)) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeNuFlatness_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
