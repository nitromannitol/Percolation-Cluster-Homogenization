import PercolationClusterHomogenization.Proofs.Conductance.FlatnessMuEnv
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessMuMeasurableEnv
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuExpectEnv
import PercolationClusterHomogenization.Proofs.Conductance.WeakConvHoldsEnv
import PercolationClusterHomogenization.Proofs.Conductance.SubcubeCrossingEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralFlatnessMu

/-!
# Display (5.32) of Armstrong and Dario with conductances: flatness of `mu` in expectation

The weighted version of `exists_lintegral_cubeMuFlatness_le` of
`Proofs/Cluster/GeneralFlatnessMu.lean`. Let `ξ = ā_{□_n}⁻¹ q = envCubeAhomInvFinite h n *ᵥ q`,
`u = envCubeMuMinimizer a □_{n+1} q` and `[u]_𝒫` its coarsening. The expectation, under the
environment law, of the pointwise bound `exists_envCubeMuFlatness_le_pointwise` with the coarse
scale `n₀ = ⌈(n + 1)/2⌉` (or `n₀ = n + 1` for the cubes of scale less than `4d`) is bounded with
the weighted inputs

* the energy of the coarsened minimizer (`exists_lintegral_coarse_envCubeMuMinimizer_le`,
  exponent `2d`),
* Lemma 5.5 (`exists_lintegral_envCubeMuRestrictError_le`),
* Lemma 5.7 (`exists_lintegral_envCubeMuGradAvg_sub_le`, around `ā_{□_k}⁻¹ q`) and the rate of
  `ā_{□_k}⁻¹ - ā_{□_n}⁻¹` (`exists_sum_sq_envCubeAhomInvFinite_mulVec_sub_le`),

the bound of the matrices (`exists_abs_envCubeAhomInvFinite_le`), the measurability of
`FlatnessMuMeasurableEnv.lean`, and the unit arithmetic (`cubeNuFlatness_arith`,
`lintegral_ofReal_le_of_le`, `lintegral_ofReal_avg_le`), which does not involve the conductances.
The statement and the shape of the constant are those of the unit statement; the conductances
change only the constants hidden in the weighted inputs (the factor `λ⁻¹` powers of the energy
bound and of Lemma 5.7, the factor `λ⁻²` of the localization step), so the constant `C` depends on
`λ`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The slope `ā_{□_n}⁻¹ q` is bounded by the entries**: if all entries of `ā_{□_m}⁻¹` are at most
`K_A`, then `|ā_{□_n}⁻¹ q|² ≤ (d⁵ K_A² + 1) |q|²`. -/
theorem sum_sq_envCubeAhomInvFinite_mulVec_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {KA : ℝ}
    (hKAb : ∀ (m : ℕ) (i j : Fin d), |envCubeAhomInvFinite h m i j| ≤ KA) (n : ℕ)
    (q : Fin d → ℝ) :
    ∑ i, ((envCubeAhomInvFinite h n *ᵥ q) i) ^ 2 ≤ (d ^ 5 * KA ^ 2 + 1) * ∑ i, q i ^ 2 := by
  set ξ := envCubeAhomInvFinite h n *ᵥ q with hξ
  set Q := ∑ i, q i ^ 2 with hQdef
  set K : ℝ := d ^ 5 * KA ^ 2 + 1 with hK
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  show ∑ i, ξ i ^ 2 ≤ K * Q
  set Ξ₂ := ∑ i, ξ i ^ 2 with hΞ₂def
  have h1 := sum_abs_mulVec_le (envCubeAhomInvFinite (d := d) h n) q
  have hsumA : ∑ i, ∑ j, |envCubeAhomInvFinite (d := d) h n i j| ≤ d ^ 2 * KA := by
    calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, KA :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hKAb n i j
      _ = d ^ 2 * KA := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h2 := sq_sum_abs_le_card_mul q
  have h3 : (0 : ℝ) ≤ ∑ i, |ξ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hq1 : (0 : ℝ) ≤ ∑ i, |q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  calc Ξ₂ ≤ (∑ i, |ξ i|) ^ 2 := sum_sq_le_sq_sum_abs_vec ξ
    _ ≤ (d ^ 2 * KA * ∑ i, |q i|) ^ 2 := by
        refine pow_le_pow_left₀ h3 (h1.trans ?_) 2
        exact mul_le_mul_of_nonneg_right hsumA hq1
    _ = d ^ 4 * KA ^ 2 * (∑ i, |q i|) ^ 2 := by ring
    _ ≤ d ^ 4 * KA ^ 2 * (d * Q) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = d ^ 5 * KA ^ 2 * Q := by ring
    _ ≤ K * Q := by rw [hK]; nlinarith

/-- **Display (5.32), uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeMuFlatness_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n : ℕ) (q : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (cubeFlatnessError ⟨n + 1, 0⟩
          (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩ (envCubeMuMinimizer a ⟨n + 1,
              0⟩ q) (partitionAnchor (openEdges a) x))
          (envCubeAhomInvFinite h n *ᵥ q)) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (9 : ℝ) ^ n *
          ((3 : ℝ) ^ (-(n : ℝ) / 4) +
            ((3 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * envCubeTau h k)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨CE, hCE, hEn⟩ := exists_lintegral_coarse_envCubeMuMinimizer_le_unif hd hpc (a := 2 * d)
    (by omega)
  obtain ⟨C55, hC55, h55⟩ := exists_lintegral_envCubeMuRestrictError_le_unif hd hpc
  obtain ⟨C57, hC57, h57⟩ := exists_lintegral_envCubeMuGradAvg_sub_le_unif hd hpc
  obtain ⟨CS, hCS, hrate⟩ := exists_sum_sq_envCubeAhomInvFinite_mulVec_sub_le_unif hd hpc
  obtain ⟨KA, hKA, hKAb⟩ := exists_abs_envCubeAhomInvFinite_le_unif hd hpc
  obtain ⟨CM, hCM, hpw⟩ := exists_envCubeMuFlatness_le_pointwise (d := d) (lam := lam)
  set K : ℝ := d ^ 5 * KA ^ 2 + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (d : ℝ) ^ 5 * KA ^ 2 := by positivity
    rw [hK]
    linarith
  set L : ℝ := 27 * 3 ^ (3 * d) with hL
  have hL0 : 0 ≤ L := by positivity
  set Cf : ℝ := C55 + 2 * C57 + 2 * CS with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨CM * (CE + 1) * K * L + 9 * (3 * CM * (Cf + 0 * K) + CM * K), by positivity,
    fun P₀ h hp n q => ?_⟩
  subst hp
  have hEn := hEn P₀ h rfl
  have h55 := h55 P₀ h rfl
  have h57 := h57 P₀ h rfl
  have hrate := hrate P₀ h rfl
  have hKAb := hKAb P₀ h rfl
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hU
  set ξ := envCubeAhomInvFinite h n *ᵥ q with hξ
  set Q := ∑ i, q i ^ 2 with hQdef
  set Ξ₂ := ∑ i, ξ i ^ 2 with hΞ₂def
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hΞ₂0 : 0 ≤ Ξ₂ := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
  have hΞ₂K : Ξ₂ ≤ K * Q := sum_sq_envCubeAhomInvFinite_mulVec_le h hKAb n q
  obtain ⟨n₀, hn₀a, hn₀m, hks, hn₀E⟩ := exists_flatness_scales d n
  have hn₀2 : ((n + 1 : ℕ) : ℝ) / 2 ≤ n₀ := by
    have : ((n + 1 : ℕ) : ℝ) ≤ ((2 * n₀ : ℕ) : ℝ) := by exact_mod_cast hn₀a
    push_cast at this ⊢
    linarith
  set s := Finset.Ico n₀ (n + 1) with hs
  have hvol : U.latticeVolume = ((3 : ℝ) ^ (n + 1)) ^ d := rfl
  have hvol0 := U.latticeVolume_pos
  have hvne : U.latticeVolume ≠ 0 := hvol0.ne'
  have I₀ : ∫⁻ a, ENNReal.ofReal (cubeCoarseEnergy (openEdges a) U (envCubeMuMinimizer a U q)) ∂μ ≤
      ENNReal.ofReal (CE * (K * Q) * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
    have hpt : ∀ a : Environment d lam,
        ENNReal.ofReal (cubeCoarseEnergy (openEdges a) U (envCubeMuMinimizer a U q)) =
        ENNReal.ofReal U.latticeVolume⁻¹ * ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
            (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q) (partitionAnchor
                (openEdges a) x)) x ^ 2) := by
      intro a
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hvol0.le), cubeCoarseEnergy]
      congr 2
      exact Finset.sum_congr rfl fun x _ => gradNormSq_eq_gradNormIn_sq_general _ _ x
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal U.latticeVolume⁻¹ * ∫⁻ a, ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
            (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q) (partitionAnchor
                (openEdges a) x)) x ^ 2) ∂μ
        ≤ ENNReal.ofReal U.latticeVolume⁻¹ * ENNReal.ofReal (CE * Q * U.latticeVolume *
            U.latticeVolume ^ (1 / ((2 * d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hEn U q) zero_le
      _ = ENNReal.ofReal (CE * Q * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hvol0.le)]
          congr 1
          have hr : U.latticeVolume ^ (1 / ((2 * d : ℕ) : ℝ)) =
              (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
            rw [hvol]
            exact three_pow_pow_rpow_inv_two_mul hd0 (n + 1)
          rw [hr, show U.latticeVolume⁻¹ * (CE * Q * U.latticeVolume *
              (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) = CE * Q * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) *
              (U.latticeVolume⁻¹ * U.latticeVolume) by ring, inv_mul_cancel₀ hvne, mul_one]
      _ ≤ ENNReal.ofReal (CE * (K * Q) * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : CE * Q ≤ CE * (K * Q) := mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hQ0 hK1) hCE
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hne : ∀ k ≤ n + 1, (U.subcubesAt k).Nonempty := fun k hk => by
    rw [← Finset.card_pos, hU, card_subcubesAt_eq_general hk,
      Rigidity.Proofs.Multiscale.card_centers hk]
    positivity
  -- the term of Lemma 5.7 around the local matrices
  set B : ℕ → Environment d lam → ℝ := fun k a => (((U.subcubesAt k).card : ℝ))⁻¹ *
    ∑ V ∈ U.subcubesAt k, ∑ j : Fin d, (envCubeMuGradAvg a V q j - ξ j) ^ 2 with hBdef
  set W : ℕ → Environment d lam → ℝ := fun k a => (((U.subcubesAt k).card : ℝ))⁻¹ *
    ∑ V ∈ U.subcubesAt k, ∑ j : Fin d,
      (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h k *ᵥ q) j) ^ 2 with hWdef
  set Dk : ℕ → ℝ := fun k => ∑ j : Fin d, ((envCubeAhomInvFinite h k *ᵥ q) j - ξ j) ^ 2 with hDk
  have hBW : ∀ k ∈ s, ∀ a, B k a ≤ 2 * W k a + 2 * Dk k := by
    intro k hk a
    have hcard : (0 : ℝ) < (U.subcubesAt k).card := by
      exact_mod_cast (hne k (Finset.mem_Ico.1 hk).2.le).card_pos
    have hpt : ∀ V ∈ U.subcubesAt k, ∑ j : Fin d, (envCubeMuGradAvg a V q j - ξ j) ^ 2 ≤
        2 * ∑ j : Fin d, (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h k *ᵥ q) j) ^ 2 +
          2 * Dk k := by
      intro V _
      rw [hDk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h k *ᵥ q) j -
        ((envCubeAhomInvFinite h k *ᵥ q) j - ξ j))]
    have hs1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs1
    simp only [hBdef, hWdef]
    have h2 := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.2 hcard.le)
    have e : (((U.subcubesAt k).card : ℝ))⁻¹ * (2 * ∑ V ∈ U.subcubesAt k, ∑ j : Fin d,
        (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h k *ᵥ q) j) ^ 2 +
          ((U.subcubesAt k).card : ℝ) * (2 * Dk k)) =
        2 * ((((U.subcubesAt k).card : ℝ))⁻¹ * ∑ V ∈ U.subcubesAt k, ∑ j : Fin d,
          (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h k *ᵥ q) j) ^ 2) + 2 * Dk k := by
      field_simp
    linarith
  have hW0 : ∀ k ∈ s, ∀ a, 0 ≤ W k a := fun k _ a =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB0 : ∀ k ∈ s, ∀ a, 0 ≤ B k a := fun k _ a =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hA0 : ∀ k ∈ s, ∀ a : Environment d lam, 0 ≤ envCubeMuRestrictError a U k q := fun k _ a =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have mW : ∀ k ∈ s, AEMeasurable (W k) μ := fun k _ =>
    (Finset.aemeasurable_fun_sum _ fun V _ => Finset.aemeasurable_fun_sum _ fun j _ =>
      (((measurable_envCubeMuGradAvg hd0 V q j).sub_const _).pow_const 2).aemeasurable).const_mul _
  have mA : ∀ k ∈ s,
      AEMeasurable (fun a : Environment d lam => envCubeMuRestrictError a U k q) μ := fun k hk =>
    aemeasurable_envCubeMuRestrictError hd0 (show k ≤ n + 1 from (Finset.mem_Ico.1 hk).2.le) q
  set T : ℕ → ℝ := fun k => ∑ l ∈ Finset.Ico k (n + 1), envCubeTau h l with hTdef
  have IW : ∀ k ∈ s, ∫⁻ a, ENNReal.ofReal (W k a) ∂μ ≤
      ENNReal.ofReal (C57 * Q * (T k + (3 : ℝ) ^ (-(k : ℝ) / 4))) := by
    intro k hk
    refine lintegral_ofReal_avg_le (hne k (Finset.mem_Ico.1 hk).2.le)
      (fun V _ a => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (fun V _ => Finset.aemeasurable_fun_sum _ fun j _ =>
        (((measurable_envCubeMuGradAvg hd0 V q j).sub_const _).pow_const 2).aemeasurable)
      fun V hV => ?_
    have h7 := h57 V q
    rw [TriadicCube.scale_of_mem_subcubesAt hV] at h7
    refine h7.trans (ENNReal.ofReal_le_ofReal ?_)
    have hτk : envCubeTau h k ≤ T k :=
      Finset.single_le_sum (f := fun l => envCubeTau h l) (fun l _ => envCubeTau_nonneg h l)
        (Finset.mem_Ico.2 ⟨le_rfl, (Finset.mem_Ico.1 hk).2⟩)
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC57 hQ0)
  have hDkb : ∀ k ∈ s, Dk k ≤ CS * Q * (T k + (3 : ℝ) ^ (-(k : ℝ) / 4)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2
    exact hrate k n hkn q
  have If : ∀ k ∈ s, ∫⁻ a, ENNReal.ofReal (envCubeMuRestrictError a U k q + B k a) ∂μ ≤
      ENNReal.ofReal (Cf * Q * (T k + (3 : ℝ) ^ (-(k : ℝ) / 4))) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨h3, h4⟩ := hks k h1 h2
    have hA := h55 k (n + 1) q h3 h2 h4
    rw [← three_rpow_neg_div_four_eq] at hA
    have hpt : ∀ a : Environment d lam, ENNReal.ofReal (envCubeMuRestrictError a U k q + B k a) ≤
        ENNReal.ofReal (envCubeMuRestrictError a U k q) + (ENNReal.ofReal 2 *
            ENNReal.ofReal (W k a) +
          ENNReal.ofReal (2 * Dk k)) := by
      intro a
      have hDk0 : 0 ≤ Dk k := Finset.sum_nonneg fun j _ => sq_nonneg _
      have h2W : 0 ≤ 2 * W k a := mul_nonneg (by norm_num) (hW0 k hk a)
      have h2D : 0 ≤ 2 * Dk k := mul_nonneg (by norm_num) hDk0
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add h2W h2D,
        ← ENNReal.ofReal_add (hA0 k hk a) (add_nonneg h2W h2D)]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [hBW k hk a]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left' (mA k hk).ennreal_ofReal, lintegral_add_left'
      (((mW k hk).ennreal_ofReal).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
    refine (add_le_add hA (add_le_add (mul_le_mul_of_nonneg_left (IW k hk) zero_le)
      le_rfl)).trans ?_
    have hDk0 : 0 ≤ Dk k := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hTk0 : 0 ≤ T k + (3 : ℝ) ^ (-(k : ℝ) / 4) :=
      add_nonneg (Finset.sum_nonneg fun l _ => envCubeTau_nonneg h l) (by positivity)
    have hX0 : 0 ≤ 2 * (C57 * Q * (T k + (3 : ℝ) ^ (-(k : ℝ) / 4))) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC57 hQ0) hTk0)
    have h2D : 0 ≤ 2 * Dk k := mul_nonneg (by norm_num) hDk0
    have hA' : 0 ≤ C55 * Q * (T k + (3 : ℝ) ^ (-(k : ℝ) / 4)) :=
      mul_nonneg (mul_nonneg hC55 hQ0) hTk0
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add hX0 h2D,
      ← ENNReal.ofReal_add hA' (add_nonneg hX0 h2D)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD := hDkb k hk
    rw [hCf]
    nlinarith
  have hf : ∀ k ∈ s, ∀ a : Environment d lam, 0 ≤ envCubeMuRestrictError a U k q + B k a :=
      fun k hk a =>
    add_nonneg (hA0 k hk a) (hB0 k hk a)
  have mf : ∀ k ∈ s, AEMeasurable (fun a : Environment d lam => envCubeMuRestrictError a U k q +
      B k a) μ := fun k hk =>
    (mA k hk).add ((Finset.aemeasurable_fun_sum _ fun V _ => Finset.aemeasurable_fun_sum _
      fun j _ => (((measurable_envCubeMuGradAvg hd0 V q j).sub_const _).pow_const
        2).aemeasurable).const_mul _)
  have hmain := lintegral_ofReal_le_of_le (μ := μ)
    (X := fun a => cubeFlatnessError U (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U
        q)
      (partitionAnchor (openEdges a) x)) ξ)
    (f₀ := fun a => cubeCoarseEnergy (openEdges a) U (envCubeMuMinimizer a U q))
    (f := fun k a => envCubeMuRestrictError a U k q + B k a)
    (g := fun _ _ => 0)
    (s := s) (a₀ := CM * (3 : ℝ) ^ (2 * n₀))
    (a := fun k => 3 * CM * (3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ k)
    (c₀ := CM * (3 : ℝ) ^ (2 * n₀) * Ξ₂ + ∑ k ∈ s, CM * (3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ k *
      (3 * ∑ j : Fin d, (ξ j - ξ j) ^ 2 + (((3 : ℝ) ^ k) ^ 2)⁻¹ * Ξ₂))
    (b₀ := CE * (K * Q) * (3 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
    (bf := fun k => Cf * Q * (T k + (3 : ℝ) ^ (-(k : ℝ) / 4)))
    (bg := fun k => 0 * (K * Q) / 3 ^ k)
    (by positivity) (fun k _ => by positivity)
    (add_nonneg (mul_nonneg (by positivity) hΞ₂0) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun j _ => sq_nonneg _)) (mul_nonneg (by positivity) hΞ₂0))))
    (fun a => cubeCoarseEnergy_nonneg _ _) hf (fun k _ a => le_rfl)
    (aemeasurable_cubeCoarseEnergy_envCubeMuMinimizer hd0 U q) mf (fun k _ => aemeasurable_const)
    (fun a => by
      have h := hpw (n + 1) n₀ hn₀2 hn₀m a q ξ (fun _ => ξ)
      simp only [add_zero]
      exact h)
    I₀ If (fun k _ => by simp) (mul_nonneg (mul_nonneg hCE (mul_nonneg hK0 hQ0)) (by positivity))
    (fun k _ => mul_nonneg (mul_nonneg hCf0 hQ0)
      (add_nonneg (Finset.sum_nonneg fun l _ => envCubeTau_nonneg h l) (by positivity)))
    (fun k _ => by simp)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  exact cubeNuFlatness_arith (τ := envCubeTau h) (envCubeTau_nonneg h) hCM hCE hCf0 le_rfl hK0
    hL0 hQ0 hΞ₂0 hΞ₂K le_rfl (three_pow_mul_rpow_le_of_le hn₀E)
    (Zc := fun _ => ∑ j : Fin d, (ξ j - ξ j) ^ 2) fun k => by simp

/-- **Display (5.32) of Armstrong and Dario** (Lemma 5.8 for `μ`), in every dimension `d ≥ 2`: the
expected mean square deviation of `[u(·, □_{n+1}, q)]_𝒫` from the affine function of slope
`ā_{□_n}⁻¹ q` is at most `C |q|² 9^n (3^{-n/4} + 3^{-n} ∑_{k ≤ n} 3^k τ_k)`. -/
theorem exists_lintegral_envCubeMuFlatness_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (q : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (cubeFlatnessError ⟨n + 1, 0⟩
          (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩ (envCubeMuMinimizer a ⟨n + 1,
              0⟩ q) (partitionAnchor (openEdges a) x))
          (envCubeAhomInvFinite h n *ᵥ q)) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (9 : ℝ) ^ n *
          ((3 : ℝ) ^ (-(n : ℝ) / 4) +
            ((3 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * envCubeTau h k)) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeMuFlatness_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


end Rigidity.Conductance
