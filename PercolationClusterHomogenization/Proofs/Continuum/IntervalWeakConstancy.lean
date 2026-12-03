import PercolationClusterHomogenization.Proofs.Continuum.IntervalCompactPrimitive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Weak constancy on intervals

An integrable function with vanishing distributional derivative on an open interval is almost
everywhere constant there.
-/

open Set MeasureTheory
open scoped ContDiff

namespace PercolationClusterHomogenization.Continuum

/-- A function with zero weak derivative on a bounded open interval is almost everywhere constant. -/
theorem ae_eq_const_of_integral_mul_deriv_eq_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x in Ioo a b, g x * deriv φ x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b), g x = c := by
  classical
  let bump : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let η : ℝ → ℝ := bump.normed volume
  have hηsmooth : ContDiff ℝ ∞ η := bump.contDiff_normed
  have hηcompact : HasCompactSupport η := bump.hasCompactSupport_normed
  have hηsupport : tsupport η ⊆ Ioo a b := by
    rw [show tsupport η = Metric.closedBall ((a + b) / 2) ((b - a) / 4) from
      bump.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have hdist := abs_le.mp hx
    constructor <;> linarith
  have hηintegral : ∫ x, η x = 1 := bump.integral_normed
  have hrestrict : ∀ (f : ℝ → ℝ), tsupport f ⊆ Ioo a b →
      (∫ x in Ioo a b, f x) = ∫ x, f x := by
    intro f hf
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
    funext x
    by_cases hx : x ∈ Ioo a b
    · simp [hx]
    · have hzero : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hf hm))
      simp [hx, hzero]
  let c : ℝ := ∫ x in Ioo a b, g x * η x
  have hpair : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ x in Ioo a b, g x * φ x) = c * ∫ x, φ x := by
    intro φ hφ hφc hφs
    let k : ℝ := ∫ x, φ x
    let f : ℝ → ℝ := fun x => φ x - k * η x
    have hf : ContDiff ℝ ∞ f := hφ.sub (contDiff_const.mul hηsmooth)
    have hfc : HasCompactSupport f := hφc.sub (show HasCompactSupport (fun x => k * η x) from hηcompact.mul_left)
    have hfs : tsupport f ⊆ Ioo a b :=
      (tsupport_sub _ _).trans (union_subset hφs ((tsupport_mul_subset_right (f := fun _ => k) (g := η)).trans hηsupport))
    have hfzero : ∫ x, f x = 0 := by
      dsimp [f]
      rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφc)
        ((hηsmooth.continuous.integrable_of_hasCompactSupport hηcompact).const_mul k),
        integral_const_mul, hηintegral]
      simp [k]
    obtain ⟨ψ, hψ, hψc, hψs, hψderiv⟩ :=
      exists_compactlySupported_primitive hf hfc hfs hfzero
    have hgf : Integrable (fun x => g x * φ x) (volume.restrict (Ioo a b)) := by
      simpa [smul_eq_mul, mul_comm] using
        hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hgη : Integrable (fun x => g x * η x) (volume.restrict (Ioo a b)) := by
      simpa [smul_eq_mul, mul_comm] using
        hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hηsmooth.continuous hηcompact
    have hz := h ψ hψ hψc hψs
    simp_rw [hψderiv] at hz
    have hz' : (∫ x in Ioo a b, g x * φ x) - k * c = 0 := by
      calc
        _ = ∫ x in Ioo a b, g x * (φ x - k * η x) := by
          simp_rw [mul_sub, show ∀ x, g x * (k * η x) = k * (g x * η x) by intro x; ring]
          rw [integral_sub hgf (hgη.const_mul k), integral_const_mul]
        _ = 0 := hz
    dsimp [k] at hz'
    linarith
  refine ⟨c, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => g x - c) (Ioo a b) :=
    hg.locallyIntegrableOn.sub (locallyIntegrableOn_const c)
  have hvanish := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 hvanish] with x hx
    exact sub_eq_zero.mp hx
  · intro φ hφ hφc hφs
    have hgf : Integrable (fun x => g x * φ x) (volume.restrict (Ioo a b)) := by
      simpa [smul_eq_mul, mul_comm] using
        hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hφi : Integrable φ (volume.restrict (Ioo a b)) :=
      (hφ.continuous.integrable_of_hasCompactSupport hφc).mono_measure Measure.restrict_le_self
    have hs : tsupport (fun x => φ x • (g x - c)) ⊆ Ioo a b := by
      exact (tsupport_mul_subset_left (f := φ) (g := fun x => g x - c)).trans hφs
    rw [← hrestrict _ hs]
    simp_rw [smul_eq_mul, mul_sub, show ∀ x, φ x * g x = g x * φ x by intro x; ring,
      show ∀ x, φ x * c = c * φ x by intro x; ring]
    rw [integral_sub hgf (hφi.const_mul c), integral_const_mul, hrestrict φ hφs,
      hpair φ hφ hφc hφs, sub_self]

end PercolationClusterHomogenization.Continuum
