import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceExtension

/-!
# Weak derivatives of zero extensions

The closure of smooth test graphs retains the distributional derivative identity.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {U : Set (Point d)}

private theorem integral_mul_integrable {f g : Point d → ℝ}
    (hf : MemLp f 2 (volume : Measure (Point d)))
    (hg : MemLp g 2 (volume : Measure (Point d))) :
    Integrable (fun x => f x * g x) volume :=
  hf.integrable_mul hg

private theorem inner_toLp_eq_integral {f g : Point d → ℝ}
    (hf : MemLp f 2 (volume : Measure (Point d)))
    (hg : MemLp g 2 (volume : Measure (Point d))) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [Real.inner_apply, hfx, hgx]

private theorem test_weak_partial (φ ψ : TestFunction (Set.univ : Set (Point d)))
    (i : Fin d) :
    (∫ x, φ.val x * partialDeriv i ψ.val x) =
      -(∫ x, partialDeriv i φ.val x * ψ.val x) := by
  have hφ : MemLp φ.val 2 (volume : Measure (Point d)) :=
    φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  have hψ : MemLp ψ.val 2 (volume : Measure (Point d)) :=
    ψ.smooth.continuous.memLp_of_hasCompactSupport ψ.compact
  have hDφ : MemLp (partialDeriv i φ.val) 2 (volume : Measure (Point d)) :=
    ((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_of_hasCompactSupport
      (φ.compact.fderiv_apply ℝ (Pi.single i 1))
  have hDψ : MemLp (partialDeriv i ψ.val) 2 (volume : Measure (Point d)) :=
    ((ψ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_of_hasCompactSupport
      (ψ.compact.fderiv_apply ℝ (Pi.single i 1))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integral_mul_integrable hDφ hψ) (integral_mul_integrable hφ hDψ)
    (integral_mul_integrable hφ hψ)
    (fun x _ => (φ.smooth.differentiable (by simp)) x)
    (fun x _ => (ψ.smooth.differentiable (by simp)) x)

private theorem ambient_closure_weak_identity (v : AmbientH1Product d)
    (hv : v ∈ closure (Set.range (ambientTestGraph (d := d))))
    (ψ : TestFunction (Set.univ : Set (Point d))) (i : Fin d) :
    inner ℝ (v 0) (((ψ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_of_hasCompactSupport
      (ψ.compact.fderiv_apply ℝ (Pi.single i 1)) |>.toLp (partialDeriv i ψ.val)) =
    -inner ℝ (v i.succ)
      ((ψ.smooth.continuous.memLp_of_hasCompactSupport ψ.compact).toLp ψ.val) := by
  let Dψ : Lp ℝ 2 (volume : Measure (Point d)) :=
    (((ψ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_of_hasCompactSupport
      (ψ.compact.fderiv_apply ℝ (Pi.single i 1))).toLp (partialDeriv i ψ.val)
  let Pψ : Lp ℝ 2 (volume : Measure (Point d)) :=
    (ψ.smooth.continuous.memLp_of_hasCompactSupport ψ.compact).toLp ψ.val
  change inner ℝ (v 0) Dψ = -inner ℝ (v i.succ) Pψ
  have hc : IsClosed {w : AmbientH1Product d |
      inner ℝ (w 0) Dψ = -inner ℝ (w i.succ) Pψ} :=
    isClosed_eq ((PiLp.continuous_apply 2 _ 0).inner continuous_const)
      (((PiLp.continuous_apply 2 _ i.succ).inner continuous_const).neg)
  apply closure_minimal ?_ hc hv
  rintro _ ⟨φ, rfl⟩
  change inner ℝ ((φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact).toLp φ.val) Dψ =
    -inner ℝ ((((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_of_hasCompactSupport
      (φ.compact.fderiv_apply ℝ (Pi.single i 1))).toLp (partialDeriv i φ.val)) Pψ
  dsimp only [Dψ, Pψ]
  rw [inner_toLp_eq_integral, inner_toLp_eq_integral]
  exact test_weak_partial φ ψ i

/-- The zero extensions of the value and gradient retain the weak derivative identity. -/
theorem zeroExtension_isWeakPartial (hU : MeasurableSet U) (u : WeakW1 U 2)
    (hu : HasZeroTrace u) (i : Fin d) :
    IsWeakPartial (Set.univ : Set (Point d)) (U.indicator u.value)
      (U.indicator (u.grad i)) i := by
  let hv : MemLp (U.indicator u.value) 2 (volume : Measure (Point d)) :=
    (memLp_indicator_iff_restrict hU).2 u.value_memLp
  let hg : MemLp (U.indicator (u.grad i)) 2 (volume : Measure (Point d)) :=
    (memLp_indicator_iff_restrict hU).2 (u.grad_memLp i)
  intro ψ
  have hp : MemLp ψ.val 2 (volume : Measure (Point d)) :=
    ψ.smooth.continuous.memLp_of_hasCompactSupport ψ.compact
  have hdp : MemLp (partialDeriv i ψ.val) 2 (volume : Measure (Point d)) :=
    ((ψ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_of_hasCompactSupport
      (ψ.compact.fderiv_apply ℝ (Pi.single i 1))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using integral_mul_integrable hv hdp
  · simpa only [Measure.restrict_univ] using integral_mul_integrable hg hp
  · have h := ambient_closure_weak_identity (zeroExtendH1Product hU (graph u))
      (zeroExtendH1Product_mem_closure hU hu) ψ i
    change inner ℝ (zeroExtendLp hU (u.value_memLp.toLp u.value)) (hdp.toLp _) =
      -inner ℝ (zeroExtendLp hU ((u.grad_memLp i).toLp (u.grad i))) (hp.toLp _) at h
    rw [zeroExtendLp_toLp, zeroExtendLp_toLp, inner_toLp_eq_integral,
      inner_toLp_eq_integral] at h
    simpa only [Measure.restrict_univ] using h

/-- The zero extension of a zero-trace Sobolev graph is an ambient Sobolev graph. -/
def WeakW1.zeroExtension (hU : MeasurableSet U) (u : WeakW1 U 2)
    (hu : HasZeroTrace u) : WeakW1 (Set.univ : Set (Point d)) 2 where
  value := U.indicator u.value
  grad := fun i => U.indicator (u.grad i)
  value_memLp := by
    simpa only [Measure.restrict_univ] using
      (memLp_indicator_iff_restrict hU).2 u.value_memLp
  grad_memLp := by
    intro i
    simpa only [Measure.restrict_univ] using
      (memLp_indicator_iff_restrict hU).2 (u.grad_memLp i)
  weak_grad := zeroExtension_isWeakPartial hU u hu

end
end PercolationClusterHomogenization.Continuum
