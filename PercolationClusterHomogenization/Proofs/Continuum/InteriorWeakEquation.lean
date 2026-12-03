import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy

/-!
# Local weak equations

Restriction preserves the representatives and distributional derivatives of a weak
Sobolev function. Scalar harmonic functions satisfy their equation against smooth tests.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators Topology

noncomputable section

/-- Regard a test supported in a smaller set as a test on the larger set. -/
def TestFunction.mono {d : ℕ} {V U : Set (Point d)} (φ : TestFunction V)
    (hVU : V ⊆ U) : TestFunction U :=
  ⟨φ.val, φ.smooth, φ.compact, φ.supported.trans hVU⟩

/-- Coordinate differentiation preserves the support of a test. -/
def TestFunction.deriv {d : ℕ} {U : Set (Point d)} (φ : TestFunction U) (i : Fin d) :
    TestFunction U where
  val := partialDeriv i φ.val
  smooth := (φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  compact := φ.compact.fderiv_apply ℝ (Pi.single i 1)
  supported := (tsupport_fderiv_apply_subset ℝ _).trans φ.supported

/-- Weak partial derivatives restrict to any subset without changing their representatives. -/
theorem IsWeakPartial.mono {d : ℕ} {V U : Set (Point d)} {u g : Point d → ℝ}
    {i : Fin d} (h : IsWeakPartial U u g i) (hVU : V ⊆ U) :
    IsWeakPartial V u g i := by
  intro φ
  let ψ := φ.mono hVU
  obtain ⟨ha, hb, hc⟩ := h ψ
  have hm : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono_set _ hVU
  refine ⟨ha.mono_measure hm, hb.mono_measure hm, ?_⟩
  have hleft (S : Set (Point d)) (hS : V ⊆ S) :
      (∫ x in S, u x * partialDeriv i φ.val x) =
        ∫ x, u x * partialDeriv i φ.val x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hh : x ∉ tsupport (partialDeriv i φ.val) := fun ht =>
      hx (hS ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) ht |> φ.supported))
    rw [image_eq_zero_of_notMem_tsupport hh, mul_zero]
  have hright (S : Set (Point d)) (hS : V ⊆ S) :
      (∫ x in S, g x * φ.val x) = ∫ x, g x * φ.val x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hS (φ.supported ht))), mul_zero]
  change (∫ x in U, u x * partialDeriv i φ.val x) =
    -(∫ x in U, g x * φ.val x) at hc
  rw [hleft V (fun _ hx => hx), hright V (fun _ hx => hx)]
  rwa [hleft U hVU, hright U hVU] at hc

/-- Restriction of a weak Sobolev graph preserves the original functions pointwise. -/
def WeakW1.restrict {d : ℕ} {V U : Set (Point d)} {p : ℝ≥0∞}
    (v : WeakW1 U p) (hVU : V ⊆ U) : WeakW1 V p where
  value := v.value
  grad := v.grad
  value_memLp := v.value_memLp.mono_measure (Measure.restrict_mono_set _ hVU)
  grad_memLp := fun i => (v.grad_memLp i).mono_measure (Measure.restrict_mono_set _ hVU)
  weak_grad := fun i => (v.weak_grad i).mono hVU

/-- A scalar harmonic graph satisfies the distributional Laplace equation on its
original gradient representatives. -/
theorem IsScalarHarmonic.test {d : ℕ} {U : Set (Point d)} {a : ℝ}
    {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (φ : TestFunction U) :
    (∑ i, ∫ x in U, v.grad i x * partialDeriv i φ.val x) = 0 := by
  have hh := hv (testGraph φ) (subset_closure ⟨φ, rfl⟩)
  have hz : inner ℝ (graphGradient (graph v)) (graphGradient (testGraph φ)) = 0 :=
    (mul_eq_zero.mp hh).resolve_left ha
  rw [PiLp.inner_apply] at hz
  have heq (i : Fin d) :
      inner ℝ ((v.grad_memLp i).toLp (v.grad i))
          ((test_partial_memLp φ i).toLp (partialDeriv i φ.val)) =
        ∫ x in U, v.grad i x * partialDeriv i φ.val x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(v.grad_memLp i).coeFn_toLp, (test_partial_memLp φ i).coeFn_toLp] with x hx hy
    rw [Real.inner_apply]
    change ((v.grad_memLp i).toLp (v.grad i)) x = v.grad i x at hx
    change ((test_partial_memLp φ i).toLp (partialDeriv i φ.val)) x =
      partialDeriv i φ.val x at hy
    rw [hx, hy]
  change (∑ i, inner ℝ ((v.grad_memLp i).toLp (v.grad i))
    ((test_partial_memLp φ i).toLp (partialDeriv i φ.val))) = 0 at hz
  simpa only [heq] using hz

/-- The weak equation localizes to any subset for tests supported there. -/
theorem IsScalarHarmonic.test_on_subset {d : ℕ} {V U : Set (Point d)} {a : ℝ}
    {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (hVU : V ⊆ U) (φ : TestFunction V) :
    (∑ i, ∫ x in V, v.grad i x * partialDeriv i φ.val x) = 0 := by
  have hh := hv.test ha (φ.mono hVU)
  change (∑ i, ∫ x in U, v.grad i x * partialDeriv i φ.val x) = 0 at hh
  have heq (i : Fin d) (S : Set (Point d)) (hS : V ⊆ S) :
      (∫ x in S, v.grad i x * partialDeriv i φ.val x) =
        ∫ x, v.grad i x * partialDeriv i φ.val x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have ht : x ∉ tsupport (partialDeriv i φ.val) := fun ht =>
      hx (hS (φ.supported ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) ht)))
    rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
  have hsum : (∑ i, ∫ x in V, v.grad i x * partialDeriv i φ.val x) =
      ∑ i, ∫ x in U, v.grad i x * partialDeriv i φ.val x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [heq i V (fun _ hx => hx), heq i U hVU]
  rw [hsum]
  exact hh

/-- Each distributional coordinate derivative of the harmonic equation vanishes. -/
theorem IsScalarHarmonic.test_deriv {d : ℕ} {U : Set (Point d)} {a : ℝ}
    {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (φ : TestFunction U) (j : Fin d) :
    (∑ i, ∫ x in U, v.grad i x * partialDeriv i (partialDeriv j φ.val) x) = 0 :=
  hv.test ha (φ.deriv j)

end
end PercolationClusterHomogenization.Continuum
