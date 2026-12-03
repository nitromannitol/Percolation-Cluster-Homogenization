import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceSobolevClosure
import PercolationClusterHomogenization.Proofs.Continuum.TestDerivativeLpBound
import PercolationClusterHomogenization.Proofs.Continuum.SmoothTestSobolev

/-!
# Sobolev integrability of zero-trace values

Smooth Sobolev estimates pass to the actual value of a zero-trace graph.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal NNReal BigOperators

/-- Sobolev integrability on a bounded domain for a zero-trace L² graph. -/
theorem WeakW1.memLp_of_hasZeroTrace {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (hu : HasZeroTrace u) (hU : Bornology.IsBounded U)
    {p q : ℝ≥0} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpd : p < d)
    (hpq : (p : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    MemLp u.value q (volume.restrict U) := by
  classical
  let μ : Measure (Point d) := volume.restrict U
  let A : ℝ≥0∞ := μ Set.univ ^ (1 / (p : ℝ) - 1 / (2 : ℝ))
  let K : ℝ≥0∞ := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure (Point d)) U p q
  have hμ : μ Set.univ ≠ ∞ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact hU.measure_lt_top.ne
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 1) hp)
  have hp2' : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
  have hA : A ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ hμ
    rw [sub_nonneg, one_div, one_div, inv_le_inv₀ (by norm_num) hp0]
    exact hp2'
  have hC : K * (∑ _i : Fin d, A) ≠ ∞ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.sum_ne_top.mpr (fun _ _ => hA)
  apply u.memLp_of_testGraph_bound hu q (K * (∑ _i : Fin d, A)) hC
  intro φ
  calc
    eLpNorm φ.val q μ ≤ K * eLpNorm (fderiv ℝ φ.val) p μ :=
      φ.eLpNorm_le_fderiv hU hp hpd hpq
    _ ≤ K * (∑ _i : Fin d, (ENNReal.ofReal ‖testGraph φ‖ * A)) :=
      mul_le_mul_right (φ.eLpNorm_fderiv_le_graph (by exact_mod_cast hp)
        (by exact_mod_cast hp2)) K
    _ = (K * (∑ _i : Fin d, A)) * ENNReal.ofReal ‖testGraph φ‖ := by
      rw [← Finset.mul_sum]
      ac_rfl

end PercolationClusterHomogenization.Continuum

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal NNReal

/-- Zero-trace values on a triadic cube belong to the first-order Sobolev range. -/
theorem WeakW1.memLp_value_triadicOpenCube {d : ℕ} (hd : 2 ≤ d)
    {m : ℕ} {a : Point d} (u : WeakW1 (triadicOpenCube m a) 2)
    (hu : HasZeroTrace u) {s : ℝ} (hs : 2 < s)
    (hsmax : s ≤ 2 * (d : ℝ) / ((d : ℝ) - 1)) :
    MemLp u.value (ENNReal.ofReal s) (volume.restrict (triadicOpenCube m a)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdp : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hs0 : 0 < s := by linarith
  let p : ℝ≥0 := ⟨2 * d / ((d : ℝ) + 1), by positivity⟩
  let q : ℝ≥0 := ⟨s, hs0.le⟩
  have hp : (1 : ℝ≥0) ≤ p := by
    change (1 : ℝ) ≤ 2 * d / ((d : ℝ) + 1)
    rw [le_div_iff₀ hdp]
    linarith
  have hp2 : p ≤ 2 := by
    change 2 * (d : ℝ) / ((d : ℝ) + 1) ≤ 2
    rw [div_le_iff₀ hdp]
    linarith
  have hpd : p < d := by
    change 2 * (d : ℝ) / ((d : ℝ) + 1) < d
    rw [div_lt_iff₀ hdp]
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have hpq : (p : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
    change (2 * (d : ℝ) / ((d : ℝ) + 1))⁻¹ - (d : ℝ)⁻¹ ≤ s⁻¹
    have heq : (2 * (d : ℝ) / ((d : ℝ) + 1))⁻¹ - (d : ℝ)⁻¹ =
        (2 * (d : ℝ) / ((d : ℝ) - 1))⁻¹ := by
      field_simp [ne_of_gt hd0, ne_of_gt hd1, ne_of_gt hdp]
      ring
    rw [heq]
    exact (inv_le_inv₀ (by positivity) hs0).2 hsmax
  have hU : Bornology.IsBounded (triadicOpenCube m a) := by
    apply (isCompact_Icc : IsCompact (Set.Icc a (a + fun _ => (3 : ℝ) ^ m - 1))).isBounded.subset
    intro x hx
    exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  have hq : (q : ℝ≥0∞) = ENNReal.ofReal s := by
    exact (ENNReal.ofReal_eq_coe_nnreal hs0.le).symm
  rw [← hq]
  exact u.memLp_of_hasZeroTrace hu hU hp hp2 hpd hpq

end PercolationClusterHomogenization.Continuum
