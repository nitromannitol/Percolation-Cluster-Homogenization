import PercolationClusterHomogenization.Proofs.Continuum.ForcedCutoffTests
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceExtension

/-!
# Cutoff multiplication of zero-trace graphs

Bounded cutoff multiplication acts continuously on Sobolev graphs and preserves
the closure of supported smooth graphs.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {U : Set (Point d)}

/-- Multiplication by an essentially bounded function on restricted L². -/
def boundedMulLp (θ : Point d → ℝ) (hθ : MemLp θ ∞ (volume.restrict U)) :
    Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict U) ∞ 2 2 (hθ.toLp θ)

/-- The multiplier acts pointwise on representatives almost everywhere. -/
theorem boundedMulLp_ae (θ : Point d → ℝ) (hθ : MemLp θ ∞ (volume.restrict U))
    (f : Lp ℝ 2 (volume.restrict U)) :
    boundedMulLp θ hθ f =ᵐ[volume.restrict U] fun x => θ x * f x := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := (2 : ℝ≥0∞)) (ContinuousLinearMap.mul ℝ ℝ)
    (hθ.toLp θ) f, MemLp.coeFn_toLp hθ] with x hx hθx
  simpa only [boundedMulLp, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply', hθx] using hx

/-- Cutoff multiplication on the value and derivative coordinates of an L² graph. -/
def cutoffH1Product (θ : Point d → ℝ) (hθ : MemLp θ ∞ (volume.restrict U))
    (hθ' : ∀ i, MemLp (partialDeriv i θ) ∞ (volume.restrict U))
    (v : H1Product U) : H1Product U :=
  WithLp.toLp 2 (Fin.cons (boundedMulLp θ hθ (v 0))
    (fun i => boundedMulLp θ hθ (v i.succ) + boundedMulLp (partialDeriv i θ) (hθ' i) (v 0)))

/-- Cutoff multiplication is continuous on the product of L² spaces. -/
theorem continuous_cutoffH1Product (θ : Point d → ℝ)
    (hθ : MemLp θ ∞ (volume.restrict U))
    (hθ' : ∀ i, MemLp (partialDeriv i θ) ∞ (volume.restrict U)) :
    Continuous (cutoffH1Product θ hθ hθ') := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (boundedMulLp θ hθ).continuous.comp (PiLp.continuous_apply 2 _ 0)
  · exact ((boundedMulLp θ hθ).continuous.comp (PiLp.continuous_apply 2 _ j.succ)).add
      ((boundedMulLp (partialDeriv j θ) (hθ' j)).continuous.comp
        (PiLp.continuous_apply 2 _ 0))

/-- Multiplication of test graphs agrees with multiplication of their representatives. -/
theorem cutoffH1Product_testGraph (θ : Point d → ℝ)
    (hθ : MemLp θ ∞ (volume.restrict U))
    (hθ' : ∀ i, MemLp (partialDeriv i θ) ∞ (volume.restrict U))
    (hs : ContDiff ℝ (⊤ : ℕ∞) θ) (φ : TestFunction U) :
    cutoffH1Product θ hθ hθ' (testGraph φ) = testGraph (φ.mulSmooth θ hs) := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [cutoffH1Product, testGraph, WithLp.ofLp_toLp, Fin.cons_zero]
    apply Lp.ext
    filter_upwards [boundedMulLp_ae θ hθ ((test_memLp φ).toLp φ.val),
      (test_memLp φ).coeFn_toLp, (test_memLp (φ.mulSmooth θ hs)).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₂] at h₁
    exact h₁.trans h₃.symm
  · simp only [cutoffH1Product, testGraph, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
    apply Lp.ext
    filter_upwards [boundedMulLp_ae θ hθ ((test_partial_memLp φ j).toLp _),
      boundedMulLp_ae (partialDeriv j θ) (hθ' j) ((test_memLp φ).toLp φ.val),
      Lp.coeFn_add (boundedMulLp θ hθ ((test_partial_memLp φ j).toLp _))
        (boundedMulLp (partialDeriv j θ) (hθ' j) ((test_memLp φ).toLp φ.val)),
      (test_partial_memLp φ j).coeFn_toLp, (test_memLp φ).coeFn_toLp,
      (test_partial_memLp (φ.mulSmooth θ hs) j).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.add_apply] at h₃
    rw [h₃, h₁, h₂, h₄, h₅, h₆, partialDeriv_mulSmooth]
    rw [mul_comm (partialDeriv j θ x) (φ.val x)]

/-- Cutoff multiplication preserves the closure of supported test graphs. -/
theorem cutoffH1Product_mem_closure (θ : Point d → ℝ)
    (hθ : MemLp θ ∞ (volume.restrict U))
    (hθ' : ∀ i, MemLp (partialDeriv i θ) ∞ (volume.restrict U))
    (hs : ContDiff ℝ (⊤ : ℕ∞) θ) {v : H1Product U}
    (hv : v ∈ closure (Set.range (testGraph (U := U)))) :
    cutoffH1Product θ hθ hθ' v ∈ closure (Set.range (testGraph (U := U))) := by
  refine closure_mono ?_ (image_closure_subset_closure_image
    (continuous_cutoffH1Product θ hθ hθ') ⟨v, hv, rfl⟩)
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  exact ⟨φ.mulSmooth θ hs, (cutoffH1Product_testGraph θ hθ hθ' hs φ).symm⟩

end
end PercolationClusterHomogenization.Continuum
