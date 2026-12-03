import PercolationClusterHomogenization.Proofs.Continuum.SmoothInteriorCaccioppoli

/-!
# Absorption for the smooth Caccioppoli estimate

The coordinatewise Young inequality applied to the squared cutoff test.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- The pointwise Young inequality for the squared cutoff test. -/
theorem cutoffSqTest_young {d : ℕ} {U : Set (Point d)} (η : TestFunction U)
    (h : Point d → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Point d) :
    (η.val x ^ 2 * ∑ i : Fin d, partialDeriv i h x ^ 2) / 2 -
        2 * (h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2) ≤
      ∑ i : Fin d, partialDeriv i h x *
        partialDeriv i (cutoffSqTest η h hh).val x := by
  have hsum :
      (∑ i : Fin d, ((η.val x * partialDeriv i h x) ^ 2 / 2 -
        2 * (h x * partialDeriv i η.val x) ^ 2)) ≤
      ∑ i : Fin d, partialDeriv i h x *
        partialDeriv i (cutoffSqTest η h hh).val x := by
    apply Finset.sum_le_sum
    intro i _
    rw [partialDeriv_cutoffSqTest]
    nlinarith [sq_nonneg (η.val x * partialDeriv i h x +
      2 * (h x * partialDeriv i η.val x))]
  have heq : (∑ i : Fin d, ((η.val x * partialDeriv i h x) ^ 2 / 2 -
      2 * (h x * partialDeriv i η.val x) ^ 2)) =
      (η.val x ^ 2 * ∑ i : Fin d, partialDeriv i h x ^ 2) / 2 -
        2 * (h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2) := by
    simp only [Finset.sum_sub_distrib, mul_pow, div_eq_mul_inv, ← Finset.sum_mul,
      ← Finset.mul_sum]
  linarith

/-- Absorption of the squared-cutoff weak identity, with integrable energies. -/
theorem cutoffSqTest_caccioppoli {d : ℕ} {U : Set (Point d)} (η : TestFunction U)
    (h : Point d → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (henergy : Integrable (fun x => η.val x ^ 2 *
      ∑ i : Fin d, partialDeriv i h x ^ 2) (volume.restrict U))
    (hcutoff : Integrable (fun x => h x ^ 2 *
      ∑ i : Fin d, partialDeriv i η.val x ^ 2) (volume.restrict U))
    (htestint : Integrable (fun x => ∑ i : Fin d, partialDeriv i h x *
      partialDeriv i (cutoffSqTest η h hh).val x) (volume.restrict U))
    (htest : (∫ x in U, ∑ i : Fin d, partialDeriv i h x *
      partialDeriv i (cutoffSqTest η h hh).val x) = 0) :
    (∫ x in U, η.val x ^ 2 * ∑ i : Fin d, partialDeriv i h x ^ 2) ≤
      4 * ∫ x in U, h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2 := by
  have hbound := integral_mono ((henergy.div_const 2).sub (hcutoff.const_mul 2))
    htestint (cutoffSqTest_young η h hh)
  change (∫ x in U, (η.val x ^ 2 * ∑ i : Fin d, partialDeriv i h x ^ 2) / 2 -
      2 * (h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2)) ≤ _ at hbound
  rw [integral_sub (henergy.div_const 2) (hcutoff.const_mul 2), integral_div,
    integral_const_mul, htest] at hbound
  linarith


/-- A smooth weakly harmonic function satisfies the compact-cutoff estimate. -/
theorem smooth_caccioppoli {d : ℕ} {U : Set (Point d)} (η : TestFunction U)
    (h : Point d → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hweak : ∀ φ : TestFunction U,
      (∫ x in U, ∑ i : Fin d, partialDeriv i h x * partialDeriv i φ.val x) = 0) :
    Integrable (fun x => η.val x ^ 2 * ∑ i : Fin d, partialDeriv i h x ^ 2)
      (volume.restrict U) ∧
    Integrable (fun x => h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2)
      (volume.restrict U) ∧
    (∫ x in U, η.val x ^ 2 * ∑ i : Fin d, partialDeriv i h x ^ 2) ≤
      4 * ∫ x in U, h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2 := by
  have hd (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
      Continuous (partialDeriv i f) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have henergy_i (i : Fin d) : Integrable (fun x => η.val x ^ 2 *
      partialDeriv i h x ^ 2) (volume.restrict U) := by
    have hc : HasCompactSupport (fun x => η.val x ^ 2 * partialDeriv i h x ^ 2) := by
      simp_rw [pow_two]
      change HasCompactSupport ((η.val * η.val) *
        (fun x => partialDeriv i h x * partialDeriv i h x))
      exact (η.compact.mul_right (f' := η.val)).mul_right
        (f' := fun x => partialDeriv i h x * partialDeriv i h x)
    exact (((η.smooth.continuous.pow 2).mul ((hd h hh i).pow 2)).integrable_of_hasCompactSupport
      hc).restrict
  have hcutoff_i (i : Fin d) : Integrable (fun x => h x ^ 2 *
      partialDeriv i η.val x ^ 2) (volume.restrict U) := by
    have hc' : HasCompactSupport (partialDeriv i η.val) :=
      η.compact.fderiv_apply ℝ (Pi.single i 1)
    have hc : HasCompactSupport (fun x => h x ^ 2 * partialDeriv i η.val x ^ 2) := by
      simp_rw [pow_two]
      change HasCompactSupport ((fun x => h x * h x) *
        (partialDeriv i η.val * partialDeriv i η.val))
      exact (hc'.mul_right (f' := partialDeriv i η.val)).mul_left
        (f := fun x => h x * h x)
    exact (((hh.continuous.pow 2).mul ((hd η.val η.smooth i).pow 2)).integrable_of_hasCompactSupport
      hc).restrict
  have henergy : Integrable (fun x => η.val x ^ 2 *
      ∑ i : Fin d, partialDeriv i h x ^ 2) (volume.restrict U) := by
    simpa only [Finset.mul_sum] using
      (integrable_finsetSum Finset.univ (fun i _ => henergy_i i))
  have hcutoff : Integrable (fun x => h x ^ 2 *
      ∑ i : Fin d, partialDeriv i η.val x ^ 2) (volume.restrict U) := by
    simpa only [Finset.mul_sum] using
      (integrable_finsetSum Finset.univ (fun i _ => hcutoff_i i))
  have htest_i (i : Fin d) : Integrable (fun x => partialDeriv i h x *
      partialDeriv i (cutoffSqTest η h hh).val x) (volume.restrict U) := by
    exact (((hd h hh i).mul (hd _ (cutoffSqTest η h hh).smooth i)).integrable_of_hasCompactSupport
      ((cutoffSqTest η h hh).compact.fderiv_apply ℝ (Pi.single i 1)).mul_left).restrict
  have htestint : Integrable (fun x => ∑ i : Fin d, partialDeriv i h x *
      partialDeriv i (cutoffSqTest η h hh).val x) (volume.restrict U) :=
    integrable_finsetSum Finset.univ (fun i _ => htest_i i)
  exact ⟨henergy, hcutoff, cutoffSqTest_caccioppoli η h hh henergy hcutoff htestint
    (hweak (cutoffSqTest η h hh))⟩

end
end PercolationClusterHomogenization.Continuum
