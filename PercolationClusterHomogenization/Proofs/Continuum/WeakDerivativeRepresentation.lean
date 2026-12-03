import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Representing bounded weak derivatives

A bounded linear functional on the image of a linear map has a norm-preserving
extension, and hence a representing vector in a real Hilbert space.
-/

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- A functional bounded by the norm of a linear image is represented by an
inner product with a vector of at most the same bound. -/
theorem exists_inner_eq_of_bound {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : V →ₗ[ℝ] H) (F : V →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ x, ‖F x‖ ≤ M * ‖T x‖) :
    ∃ g : H, ‖g‖ ≤ M ∧ ∀ x, inner ℝ g (T x) = F x := by
  have hk : T.ker ≤ F.ker := by
    intro x hx
    have ht : T x = 0 := LinearMap.mem_ker.mp hx
    have hf := h x
    rw [ht, norm_zero, mul_zero, norm_le_zero_iff] at hf
    exact LinearMap.mem_ker.mpr hf
  let L : T.range →ₗ[ℝ] ℝ :=
    (T.ker.liftQ F hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hL (x : V) : L ⟨T x, LinearMap.mem_range_self T x⟩ = F x := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply T.ker F x
  have hbound (y : T.range) : ‖L y‖ ≤ M * ‖y‖ := by
    obtain ⟨x, hx⟩ := y.property
    have hy : y = ⟨T x, LinearMap.mem_range_self T x⟩ := Subtype.ext hx.symm
    rw [hy, hL]
    exact h x
  let l : StrongDual ℝ T.range := L.mkContinuous M hbound
  have hl : ‖l‖ ≤ M := LinearMap.mkContinuous_norm_le L hM hbound
  obtain ⟨G, hG, hnorm⟩ := exists_extension_norm_eq T.range l
  refine ⟨(InnerProductSpace.toDual ℝ H).symm G, ?_, ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map, hnorm] using hl
  · intro x
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hG ⟨T x, LinearMap.mem_range_self T x⟩).trans (hL x)

open MeasureTheory
open scoped ENNReal

/-- Smooth compactly supported scalar functions supported in a set form a vector space. -/
def testSpace {d : ℕ} (U : Set (Point d)) : Submodule ℝ (Point d → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ U}
  zero_mem' := ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp only [tsupport_zero, Set.empty_subset]⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add f g).trans (Set.union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ : Point d => c) f).trans hf.2.2⟩

/-- The bundled test associated with a member of the test space. -/
def testSpace.toTestFunction {d : ℕ} {U : Set (Point d)} (φ : testSpace U) :
    TestFunction U := ⟨φ, φ.property.1, φ.property.2.1, φ.property.2.2⟩

/-- The scalar L² class of a smooth compactly supported function. -/
def testSpace.toLp {d : ℕ} (U : Set (Point d)) :
    testSpace U →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) where
  toFun φ := (test_memLp (testSpace.toTestFunction φ)).toLp φ
  map_add' φ ψ := by
    exact MemLp.toLp_add (test_memLp (testSpace.toTestFunction φ)) (test_memLp (testSpace.toTestFunction ψ))
  map_smul' c φ := by
    exact MemLp.toLp_const_smul c (test_memLp (testSpace.toTestFunction φ))

/-- The scalar L² class of a coordinate derivative of a test function. -/
def testSpace.partialLp {d : ℕ} (U : Set (Point d)) (i : Fin d) :
    testSpace U →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) where
  toFun φ := (test_partial_memLp (testSpace.toTestFunction φ) i).toLp (partialDeriv i φ)
  map_add' φ ψ := by
    have heq : partialDeriv i (φ + ψ : testSpace U) =
        partialDeriv i φ + partialDeriv i ψ := by
      funext x
      simp only [partialDeriv, Submodule.coe_add, fderiv_add
        (φ.property.1.differentiable (by simp) x)
        (ψ.property.1.differentiable (by simp) x), add_apply, Pi.add_apply]
    calc
      _ = ((test_partial_memLp (testSpace.toTestFunction φ) i).add
          (test_partial_memLp (testSpace.toTestFunction ψ) i)).toLp _ :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun heq x)
      _ = _ := MemLp.toLp_add (test_partial_memLp (testSpace.toTestFunction φ) i)
        (test_partial_memLp (testSpace.toTestFunction ψ) i)
  map_smul' c φ := by
    have heq : partialDeriv i (c • φ : testSpace U) = c • partialDeriv i φ := by
      funext x
      simp only [partialDeriv, Submodule.coe_smul, fderiv_const_smul
        (φ.property.1.differentiable (by simp) x), smul_apply, Pi.smul_apply]
    calc
      _ = ((test_partial_memLp (testSpace.toTestFunction φ) i).const_smul c).toLp _ :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun heq x)
      _ = _ := MemLp.toLp_const_smul c (test_partial_memLp (testSpace.toTestFunction φ) i)

private theorem inner_toLp_eq_integral {d : ℕ} {U : Set (Point d)}
    {f g : Point d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x in U, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [Real.inner_apply, hx, hy]

/-- An L² bound on a distributional coordinate derivative gives an L² representative. -/
theorem exists_weakPartial_of_bound {d : ℕ} {U : Set (Point d)}
    (f : Point d → ℝ) (hf : MemLp f 2 (volume.restrict U)) (i : Fin d)
    (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ φ : TestFunction U,
      |∫ x in U, f x * partialDeriv i φ.val x| ≤
        M * ‖(test_memLp φ).toLp φ.val‖) :
    ∃ g : Point d → ℝ, ∃ hg : MemLp g 2 (volume.restrict U),
      IsWeakPartial U f g i ∧ ‖hg.toLp g‖ ≤ M := by
  let F : testSpace U →ₗ[ℝ] ℝ :=
    -((innerSL ℝ (hf.toLp f)).toLinearMap.comp (testSpace.partialLp U i))
  have hF (φ : testSpace U) : F φ = -(∫ x in U, f x * partialDeriv i φ x) := by
    change -inner ℝ (hf.toLp f)
      ((test_partial_memLp (testSpace.toTestFunction φ) i).toLp (partialDeriv i φ)) = _
    rw [inner_toLp_eq_integral]
  have hb (φ : testSpace U) : ‖F φ‖ ≤ M * ‖testSpace.toLp U φ‖ := by
    rw [hF, norm_neg, Real.norm_eq_abs]
    exact h (testSpace.toTestFunction φ)
  obtain ⟨g, hg, hrep⟩ := exists_inner_eq_of_bound (testSpace.toLp U) F M hM hb
  refine ⟨g, Lp.memLp g, ?_, ?_⟩
  · intro φ
    let ψ : testSpace U := ⟨φ.val, φ.smooth, φ.compact, φ.supported⟩
    have heq : (∫ x in U, g x * φ.val x) =
        -(∫ x in U, f x * partialDeriv i φ.val x) := by
      calc
        _ = inner ℝ ((Lp.memLp g).toLp g) ((test_memLp φ).toLp φ.val) :=
          (inner_toLp_eq_integral (Lp.memLp g) (test_memLp φ)).symm
        _ = _ := by
          rw [Lp.toLp_coeFn]
          have hr := hrep ψ
          change inner ℝ g ((test_memLp φ).toLp φ.val) = F ψ at hr
          exact hr.trans (hF ψ)
    refine ⟨hf.integrable_mul (test_partial_memLp φ i),
      (Lp.memLp g).integrable_mul (test_memLp φ), ?_⟩
    linarith
  · simpa only [Lp.toLp_coeFn] using hg

end
end PercolationClusterHomogenization.Continuum
