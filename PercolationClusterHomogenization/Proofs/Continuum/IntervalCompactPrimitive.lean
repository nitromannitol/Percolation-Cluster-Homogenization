import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Compactly supported primitives on an interval

A smooth function with zero integral and compact support in an open interval has a smooth
primitive supported in that interval.
-/

open Set MeasureTheory
open scoped ContDiff

namespace PercolationClusterHomogenization.Continuum

/-- A smooth, compactly supported, mean-zero function on an interval has a smooth
compactly supported primitive in the same interval. -/
theorem exists_compactlySupported_primitive {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hsupport : tsupport φ ⊆ Ioo a b) (hzero : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo a b ∧ ∀ x, deriv ψ x = φ x := by
  classical
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨u, hu⟩ := hcompact.exists_isLeast hne
    obtain ⟨v, hv⟩ := hcompact.exists_isGreatest hne
    obtain ⟨l, hal, hlu⟩ := exists_between (hsupport hu.1).1
    obtain ⟨r, hvr, hrb⟩ := exists_between (hsupport hv.1).2
    have hφbounds : tsupport φ ⊆ Ioo l r := by
      intro x hx
      exact ⟨lt_of_lt_of_le hlu (hu.2 hx), lt_of_le_of_lt (hv.2 hx) hvr⟩
    let ψ : ℝ → ℝ := fun x => ∫ t in l..x, φ t
    have hderiv : ∀ x, HasDerivAt ψ (φ x) x := by
      intro x
      exact intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable l x)
        hφ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
    have hd : deriv ψ = φ := funext fun x => (hderiv x).deriv
    have hψbounds : tsupport ψ ⊆ Icc l r := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      by_contra hn
      have hzeroψ : ψ x = 0 := by
        by_cases hxl : x ≤ l
        · dsimp [ψ]
          rw [intervalIntegral.integral_symm, neg_eq_zero]
          calc
            (∫ t in x..l, φ t) = ∫ _ in x..l, (0 : ℝ) := by
              apply intervalIntegral.integral_congr_Ioo_of_le hxl
              intro t ht
              have ht' : t ∉ tsupport φ := by
                intro hmem
                exact (not_lt_of_ge ht.2.le) (hφbounds hmem).1
              exact image_eq_zero_of_notMem_tsupport ht'
            _ = 0 := intervalIntegral.integral_zero
        · have hrx : r ≤ x := by
            have : ¬ x ∈ Icc l r := hn
            simp only [mem_Icc, not_and_or, not_le] at this
            rcases this with h | h
            · exact False.elim (hxl h.le)
            · exact h.le
          dsimp [ψ]
          rw [intervalIntegral.integral_eq_integral_of_support_subset ?_, hzero]
          intro t ht
          have ht' := hφbounds (subset_tsupport φ ht)
          exact ⟨ht'.1, le_trans ht'.2.le hrx⟩
      exact hx hzeroψ
    refine ⟨ψ, ?_, ?_, ?_, fun x => congrFun hd x⟩
    · rw [contDiff_infty_iff_deriv, hd]
      exact ⟨fun x => (hderiv x).differentiableAt, hφ⟩
    · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hψbounds
    · intro x hx
      exact ⟨lt_of_lt_of_le hal (hψbounds hx).1, lt_of_le_of_lt (hψbounds hx).2 hrb⟩
  · have hφzero : φ = 0 := tsupport_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hne)
    subst φ
    exact ⟨0, contDiff_zero_fun, HasCompactSupport.zero, by simp, by simp⟩

end PercolationClusterHomogenization.Continuum
