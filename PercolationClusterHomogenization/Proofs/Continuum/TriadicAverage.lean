import PercolationClusterHomogenization.Proofs.Continuum.TriadicInteriorScale
import PercolationClusterHomogenization.Proofs.Continuum.CubeNormalizationBounds
import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates

/-!
# Physical cube averages

The volume of each interior cube is uniformly comparable with the lattice scale.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The volume of an open cube in coordinate space. -/
theorem volume_openCube {d : ℕ} (a : Point d) (s : ℝ) :
    volume (openCube a s) = ENNReal.ofReal s ^ d := by
  have heq : openCube a s = Set.pi Set.univ (fun i => Set.Ioo (a i) (a i + s)) := by
    ext x
    simp [openCube]
  rw [heq, Real.volume_pi_Ioo]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Open and closed coordinate cubes have equal restricted Lebesgue measure. -/
theorem restrict_openCube_eq_closed {d : ℕ} (a : Point d) (s : ℝ) :
    volume.restrict (openCube a s) = volume.restrict
      {x : Point d | ∀ i, a i ≤ x i ∧ x i ≤ a i + s} := by
  apply Measure.restrict_congr_set
  have ho : openCube a s = Set.pi Set.univ (fun i => Set.Ioo (a i) (a i + s)) := by
    ext x
    simp [openCube]
  have hc : {x : Point d | ∀ i, a i ≤ x i ∧ x i ≤ a i + s} =
      Set.pi Set.univ (fun i => Set.Icc (a i) (a i + s)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  rw [ho, hc]
  exact Measure.pi_Ioo_ae_eq_pi_Icc

/-- The inner cube has volume at least a dimension-dependent fraction of the lattice scale. -/
theorem normalization_mul_two_inv_pow_le_volume_innerCube {d l m : ℕ}
    (hl : 1 ≤ l) (hlm : l < m) (a : Point d) :
    (2 : ℝ≥0∞)⁻¹ ^ d * cubeNormalization d m ≤
      volume (openCube a ((3 : ℝ) ^ m - (3 : ℝ) ^ l)) := by
  have hs := (triadic_inner_scale_bounds hl hlm).2
  have hp : 0 ≤ (3 : ℝ) ^ m := by positivity
  have hbase : (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞) ^ m ≤
      ENNReal.ofReal ((3 : ℝ) ^ m - (3 : ℝ) ^ l) := by
    calc
      _ = ENNReal.ofReal ((3 : ℝ) ^ m / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num)]
        norm_num [div_eq_mul_inv, mul_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  rw [volume_openCube, cubeNormalization, Nat.mul_comm d m, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase d

/-- The Lᵖ norm normalized by the Lebesgue volume of its domain. -/
noncomputable def volumeAveragePower {d : ℕ} (U : Set (Point d)) (p : ℝ) (g : Point d → ℝ) : ℝ≥0∞ :=
  ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (|g x| ^ p)) ^ (1 / p)

/-- A volume lower bound converts a lattice-normalized power to a physical average. -/
theorem volumeAveragePower_le_normalizedPower {d m : ℕ} (U : Set (Point d))
    {p : ℝ} (hp : 1 ≤ p) (g : Point d → ℝ)
    (hvol : (2 : ℝ≥0∞)⁻¹ ^ d * cubeNormalization d m ≤ volume U) :
    volumeAveragePower U p g ≤ (2 : ℝ≥0∞) ^ d * normalizedPower m U p g := by
  have hinv : (volume U)⁻¹ ≤ (2 : ℝ≥0∞) ^ d * (cubeNormalization d m)⁻¹ := by
    have h := ENNReal.inv_le_inv.mpr hvol
    rw [ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, inv_inv] at h
    exact h
  have hp0 : 0 ≤ 1 / p := one_div_nonneg.mpr (by linarith)
  have hp1 : 1 / p ≤ 1 := (div_le_one₀ (by linarith)).2 (by linarith)
  unfold volumeAveragePower normalizedPower
  calc
    _ ≤ (((2 : ℝ≥0∞) ^ d * (cubeNormalization d m)⁻¹) *
      ∫⁻ x in U, ENNReal.ofReal (|g x| ^ p)) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (mul_le_mul_left hinv _) hp0
    _ = ((2 : ℝ≥0∞) ^ d) ^ (1 / p) *
        ((cubeNormalization d m)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (|g x| ^ p)) ^ (1 / p) := by
      rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hp0]
    _ ≤ (2 : ℝ≥0∞) ^ d *
        ((cubeNormalization d m)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (|g x| ^ p)) ^ (1 / p) := by
      apply mul_le_mul_left
      simpa using ENNReal.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d by exact one_le_pow₀ (by norm_num)) hp1

end PercolationClusterHomogenization.Continuum
