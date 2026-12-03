import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Weak derivatives under dilation

A positive dilation transports the actual value and gradient representatives
of a weak Sobolev graph between matched domains.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal Topology Pointwise

noncomputable section

/-- A test transported by inverse dilation. -/
def TestFunction.dilate {d : ℕ} {U : Set (Point d)} (φ : TestFunction U)
    {a : ℝ} (ha : a ≠ 0) : TestFunction (a • U) where
  val := fun x => φ.val (a⁻¹ • x)
  smooth := φ.smooth.comp (by fun_prop)
  compact := φ.compact.comp_smul (inv_ne_zero ha)
  supported := by
    intro x hx
    have ht : a⁻¹ • x ∈ tsupport φ.val :=
      tsupport_comp_subset_preimage φ.val (show Continuous (fun x : Point d => a⁻¹ • x) by fun_prop) hx
    exact (mem_smul_set_iff_inv_smul_mem₀ ha U x).2 (φ.supported ht)

/-- The derivative of a test transported by inverse dilation. -/
theorem TestFunction.partialDeriv_dilate {d : ℕ} {U : Set (Point d)}
    (φ : TestFunction U) {a : ℝ} (ha : a ≠ 0) (i : Fin d) (x : Point d) :
    partialDeriv i (φ.dilate ha).val x = a⁻¹ * partialDeriv i φ.val (a⁻¹ • x) := by
  change fderiv ℝ (fun y : Point d => φ.val (a⁻¹ • y)) x (Pi.single i 1) = _
  rw [fderiv_comp_smul]
  simp [partialDeriv, smul_eq_mul]

/-- Pullback by a nonzero dilation preserves `Lᵖ` membership on matched domains. -/
theorem memLp_comp_smul_restrict {d : ℕ} {U : Set (Point d)} (hU : MeasurableSet U)
    {a : ℝ} (ha : a ≠ 0) {p : ℝ≥0∞} {f : Point d → ℝ}
    (hf : MemLp f p (volume.restrict (a • U))) :
    MemLp (fun x => f (a • x)) p (volume.restrict U) := by
  have hmeas : Measurable (fun x : Point d => a • x) := by fun_prop
  have htarget : MeasurableSet (a • U) := by
    rw [show a • U = (fun x : Point d => a⁻¹ • x) ⁻¹' U by
      ext x; exact mem_smul_set_iff_inv_smul_mem₀ ha U x]
    exact hU.preimage (by fun_prop)
  have hpre : (fun x : Point d => a • x) ⁻¹' (a • U) = U := by
    ext x
    simp [mem_smul_set_iff_inv_smul_mem₀ ha, ha]
  have hmap : Measure.map (fun x : Point d => a • x) (volume.restrict U) =
      ENNReal.ofReal |(a ^ d)⁻¹| • volume.restrict (a • U) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map hmeas htarget, Measure.map_addHaar_smul volume ha,
      Measure.restrict_smul]
    simp
  apply MemLp.comp_of_map (f := fun x : Point d => a • x) _ hmeas.aemeasurable
  rw [hmap]
  exact hf.smul_measure (by simp)

/-- Weak partial derivatives obey the chain rule under positive dilation. -/
theorem WeakW1.weakPartial_comp_smul {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {a : ℝ} (ha : 0 < a)
    (u : WeakW1 (a • U) 2) (i : Fin d) :
    IsWeakPartial U (fun x => u.value (a • x)) (fun x => a * u.grad i (a • x)) i := by
  intro φ
  let ψ := φ.dilate (ne_of_gt ha)
  have hu := memLp_comp_smul_restrict hU (ne_of_gt ha) u.value_memLp
  have hg := (memLp_comp_smul_restrict hU (ne_of_gt ha) (u.grad_memLp i)).const_mul a
  refine ⟨hu.integrable_mul (test_partial_memLp φ i),
    hg.integrable_mul (test_memLp φ), ?_⟩
  have hs := (u.weak_grad i ψ).2.2
  have hl := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Point d))
    (fun y => u.value y * partialDeriv i ψ.val y) U ha
  have hr := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Point d))
    (fun y => u.grad i y * ψ.val y) U ha
  have hleft (x : Point d) :
      u.value (a • x) * partialDeriv i ψ.val (a • x) =
        a⁻¹ * (u.value (a • x) * partialDeriv i φ.val x) := by
    rw [show ψ = φ.dilate (ne_of_gt ha) from rfl, TestFunction.partialDeriv_dilate]
    simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul]
    ring
  have hright (x : Point d) : u.grad i (a • x) * ψ.val (a • x) =
      u.grad i (a • x) * φ.val x := by
    dsimp [ψ, TestFunction.dilate]
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul]
  simp_rw [hleft, integral_const_mul] at hl
  simp_rw [hright] at hr
  rw [hs, smul_neg] at hl
  rw [← hr] at hl
  have he : a⁻¹ * (∫ x in U, u.value (a • x) * partialDeriv i φ.val x) =
      -(∫ x in U, u.grad i (a • x) * φ.val x) := by
    exact hl
  simp_rw [show ∀ x, a * u.grad i (a • x) * φ.val x =
      a * (u.grad i (a • x) * φ.val x) by intro x; ring, integral_const_mul]
  calc
    _ = a * (a⁻¹ * (∫ x in U, u.value (a • x) * partialDeriv i φ.val x)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul]
    _ = _ := by rw [he, mul_neg]

/-- Positive dilation sends a centered coordinate box to the matching box. -/
theorem smul_centeredBox {d : ℕ} {a r : ℝ} (ha : 0 < a) :
    a • {x : Point d | ∀ i, |x i| < r} =
      {x : Point d | ∀ i, |x i| < a * r} := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt ha)]
  simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr ha)]
  apply forall_congr'
  intro i
  constructor
  · intro h
    have h' := (mul_lt_mul_iff_right₀ ha).2 h
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul] at h'
    exact h'
  · intro h
    have h' := (mul_lt_mul_iff_left₀ (inv_pos.mpr ha)).2 h
    calc
      a⁻¹ * |x i| = |x i| * a⁻¹ := mul_comm _ _
      _ < a * r * a⁻¹ := h'
      _ = r := by field_simp [ne_of_gt ha]

/-- Pull back a weak Sobolev graph along a positive dilation. -/
def WeakW1.comp_smul {d : ℕ} {U : Set (Point d)} (hU : MeasurableSet U)
    {a : ℝ} (ha : 0 < a) (u : WeakW1 (a • U) 2) : WeakW1 U 2 where
  value := fun x => u.value (a • x)
  grad := fun i x => a * u.grad i (a • x)
  value_memLp := memLp_comp_smul_restrict hU (ne_of_gt ha) u.value_memLp
  grad_memLp := fun i => (memLp_comp_smul_restrict hU (ne_of_gt ha) (u.grad_memLp i)).const_mul a
  weak_grad := u.weakPartial_comp_smul hU ha

end
end PercolationClusterHomogenization.Continuum
