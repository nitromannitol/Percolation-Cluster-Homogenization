import PercolationClusterHomogenization.Proofs.Cluster.GeneralRhoCenteredTail
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSIUpgrade

/-!
# Centered tail of the mesoscopic energy defect

The centered concentration estimate combines with the mean and localization estimates and the
subadditive comparison to control the energy defect of a larger cube.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Percolation

variable {d : ℕ}

/-- A centered tail for the energy defect, with independent scales and additive tolerance. -/
theorem exists_cubeRho_centered_tail_of_decay [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → cubeOmegaD (d := d) p n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * cubeTau (d := d) p l) :
    ∃ C r A a : ℝ, 0 ≤ C ∧ 1 / 3 ≤ r ∧ r < 1 ∧ 0 ≤ A ∧ 0 < a ∧
      ∃ a₁ : ℝ, 0 < a₁ ∧ ∃ C₂ : ℝ≥0∞, C₂ ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {S : ℝ},
      (∀ v : Fin d → ℝ, ∑ i, |((cubeAhom p)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) →
      ∀ n j ℓ : ℕ, ℓ ≤ n → ∀ u : ℝ, 0 ≤ u →
        latticeBondLaw d p {ω | ¬ (PartitionSizeLe ω ⟨n + 3 + j, 0⟩ ℓ ∧
          cubeRho p ω ⟨n + 3 + j, 0⟩ ≤
            C * r ^ n + A * Real.exp (-a * (3 : ℝ) ^ n) * cubeRhoCap d S ℓ + u +
              rhoSubaddConst d S ℓ * (1 / √((3 : ℝ) ^ n)))} ≤
        ENNReal.ofReal (((3 : ℝ) ^ (n + 3 + j)) ^ d *
          (2 * Real.exp (-a₁ * (3 : ℝ) ^ (ℓ + 3)))) +
        ENNReal.ofReal (((3 : ℝ) ^ (3 + j)) ^ d) *
          (2 * C₂ * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n))) +
        ENNReal.ofReal ((27 : ℝ) ^ d * Real.exp
          (-(2 * ((3 : ℝ) ^ j) ^ d * u ^ 2 / (cubeRhoCap d S ℓ) ^ 2))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, r, A₀, a, hC, hr13, hr1, hA₀, ha, hmean⟩ :=
    exists_integral_min_cubeRhoStat_le_mean_add_localization hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 h59
  obtain ⟨a₁, ha₁, hreach⟩ := measure_not_partitionSizeLe_le hd hpc
  obtain ⟨C₂, hC₂, c, hc, hgood⟩ := exists_measure_not_cubeStatGood_le hd hpc
  refine ⟨C, r, A₀, a, hC, hr13, hr1, hA₀, ha, a₁, ha₁, C₂, hC₂, c, hc,
    fun {S} hSb n j ℓ hℓn u hu => ?_⟩
  set μ := latticeBondLaw d p with hμ
  set U : TriadicCube d := ⟨n + 3 + j, 0⟩ with hU
  set A := (⟨3, 0⟩ : TriadicCube d).toIntegerCube.vertices with hA
  set B := (⟨j, 0⟩ : TriadicCube d).toIntegerCube.vertices with hB
  have hAc : (A.card : ℝ) = 27 ^ d := by
    rw [hA, TriadicCube.card_toIntegerCube_vertices]
    change ((3 : ℝ) ^ 3) ^ d = _
    norm_num
  have hBc : (B.card : ℝ) = ((3 : ℝ) ^ j) ^ d := by
    rw [hB, TriadicCube.card_toIntegerCube_vertices]
    rfl
  have hBpos : (0 : ℝ) < B.card := by rw [hBc]; positivity
  have hBne : B.Nonempty := Finset.card_pos.1 (by exact_mod_cast hBpos)
  have hsubc : ((U.subcubesAt n).card : ℝ) = ((3 : ℝ) ^ (3 + j)) ^ d := by
    rw [hU, card_subcubesAt_eq_general (show n ≤ n + 3 + j by omega),
      Rigidity.Proofs.Multiscale.card_centers (show n ≤ n + 3 + j by omega),
      show n + 3 + j - n = 3 + j by omega]
    push_cast
    rfl
  set C₁ := cubeRhoCap d S ℓ with hC₁
  have hC₁0 : 0 < C₁ := cubeRhoCap_pos d S ℓ
  set t : ℝ := C * r ^ n + A₀ * Real.exp (-a * (3 : ℝ) ^ n) * C₁ + u with ht
  let X : Vertex d → Vertex d → Configuration d → ℝ := fun a b ω =>
    min (cubeRhoStat p ⟨n, a + (27 : ℤ) • b⟩ ω) C₁
  set E₁ := {ω : Configuration d | ¬ PartitionSizeLe ω U ℓ} with hE₁
  set E₂ := ⋃ V ∈ U.subcubesAt n, {ω : Configuration d | ¬ CubeStatGood ω V} with hE₂
  set E₃ := ⋃ a ∈ A, {ω : Configuration d |
    (∑ b ∈ B, ∫ ω, X a b ω ∂μ) + (B.card : ℝ) * u ≤ ∑ b ∈ B, X a b ω} with hE₃
  have hsub : {ω | ¬ (PartitionSizeLe ω U ℓ ∧ cubeRho p ω U ≤
      t + rhoSubaddConst d S ℓ * (1 / √((3 : ℝ) ^ n)))} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have hSL : PartitionSizeLe ω U ℓ := not_not.1 h1
    have hSG : ∀ V ∈ U.subcubesAt n, CubeStatGood ω V := fun V hV => by
      by_contra hV'
      exact h2 (Set.mem_iUnion₂.2 ⟨V, hV, hV'⟩)
    have hclass : ∀ a ∈ A, ∑ b ∈ B, X a b ω ≤ (B.card : ℝ) * t := by
      intro z hz
      have hnobad : ¬ (∑ b ∈ B, ∫ ω, X z b ω ∂μ) + (B.card : ℝ) * u ≤
          ∑ b ∈ B, X z b ω := fun h => h3 (Set.mem_iUnion₂.2 ⟨z, hz, h⟩)
      have hsummean : (∑ b ∈ B, ∫ ω, X z b ω ∂μ) ≤
          (B.card : ℝ) * (C * r ^ n + A₀ * Real.exp (-a * (3 : ℝ) ^ n) * C₁) := by
        calc ∑ b ∈ B, ∫ ω, X z b ω ∂μ ≤
            ∑ _b ∈ B, (C * r ^ n + A₀ * Real.exp (-a * (3 : ℝ) ^ n) * C₁) := by
              refine Finset.sum_le_sum fun b _ => ?_
              exact hmean ⟨n, z + (27 : ℤ) • b⟩ hC₁0.le
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [ht]
      nlinarith
    have hS : ∑ a ∈ A, ∑ b ∈ B, X a b ω ≤ (A.card : ℝ) * ((B.card : ℝ) * t) := by
      calc ∑ a ∈ A, ∑ b ∈ B, X a b ω ≤ ∑ _a ∈ A, (B.card : ℝ) * t := Finset.sum_le_sum hclass
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    apply hω
    refine ⟨hSL, ?_⟩
    exact cubeRho_le_of_cappedClassSum hd hpc hℓn hSb hSL hSG hS
  have hP₁ : μ E₁ ≤ ENNReal.ofReal (((3 : ℝ) ^ (n + 3 + j)) ^ d *
      (2 * Real.exp (-a₁ * (3 : ℝ) ^ (ℓ + 3)))) := hreach U ℓ
  have hP₂ : μ E₂ ≤ ENNReal.ofReal (((3 : ℝ) ^ (3 + j)) ^ d) *
      (2 * C₂ * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ V ∈ U.subcubesAt n, μ {ω | ¬ CubeStatGood ω V}
        ≤ ∑ _V ∈ U.subcubesAt n, 2 * C₂ * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n)) :=
          Finset.sum_le_sum fun V hV => (hgood V).trans
            (by rw [TriadicCube.scale_of_mem_subcubesAt hV])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hsubc]
  have hP₃ : μ E₃ ≤ ENNReal.ofReal ((27 : ℝ) ^ d *
      Real.exp (-(2 * ((3 : ℝ) ^ j) ^ d * u ^ 2 / C₁ ^ 2))) := by
    rw [hE₃]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ a ∈ A, μ {ω | (∑ b ∈ B, ∫ ω, X a b ω ∂μ) + (B.card : ℝ) * u ≤
            ∑ b ∈ B, X a b ω} ≤
        ∑ _a ∈ A, ENNReal.ofReal (Real.exp (-(2 * (B.card : ℝ) * u ^ 2 / C₁ ^ 2))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          apply ENNReal.ofReal_le_ofReal
          exact measureReal_sum_min_cubeRhoStat_ge_mean_add hd0 p n a hC₁0 B hBne hu
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hAc, hBc,
          ← ENNReal.ofReal_mul (by positivity)]
  calc μ {ω | ¬ (PartitionSizeLe ω U ℓ ∧ cubeRho p ω U ≤
        t + rhoSubaddConst d S ℓ * (1 / √((3 : ℝ) ^ n)))} ≤ μ (E₁ ∪ E₂ ∪ E₃) := measure_mono hsub
    _ ≤ μ E₁ + μ E₂ + μ E₃ := (measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hP₁ hP₂) hP₃

end Rigidity.Percolation
