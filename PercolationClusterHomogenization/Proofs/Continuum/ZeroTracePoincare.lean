import PercolationClusterHomogenization.Proofs.Continuum.ForcedCutoffTests

/-!
# The zero-trace closure: linear structure, weak derivatives and a Poincaré inequality

The closure of the supported smooth test graphs is a submodule of the L² graph space.
Its elements keep the weak derivative identity on the domain. On a domain of bounded
width in one coordinate, the value is controlled by the derivative in that coordinate:
integrating by parts against the coordinate gives `‖φ‖² = -2 ∫ (xᵢ - c) φ ∂ᵢφ`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {U : Set (Point d)}

/-- The zero test function. -/
def TestFunction.zero : TestFunction U where
  val := fun _ => 0
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  supported := by simp [tsupport]

private theorem tsupport_add_subset' (f g : Point d → ℝ) :
    tsupport (f + g) ⊆ tsupport f ∪ tsupport g :=
  closure_minimal ((Function.support_add f g).trans
    (union_subset_union (subset_tsupport f) (subset_tsupport g)))
    ((isClosed_tsupport f).union (isClosed_tsupport g))

/-- The sum of two supported tests. -/
def TestFunction.add (φ ψ : TestFunction U) : TestFunction U where
  val := φ.val + ψ.val
  smooth := φ.smooth.add ψ.smooth
  compact := IsCompact.of_isClosed_subset (IsCompact.union φ.compact ψ.compact)
    (isClosed_tsupport _) (tsupport_add_subset' _ _)
  supported := (tsupport_add_subset' _ _).trans (union_subset φ.supported ψ.supported)

private theorem toLp_congr_fun {μ : Measure (Point d)} {f g : Point d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : f = g) : hf.toLp f = hg.toLp g := by
  subst h
  rfl

private theorem partialDeriv_add_test (φ ψ : TestFunction U) (j : Fin d) :
    partialDeriv j (φ.add ψ).val = partialDeriv j φ.val + partialDeriv j ψ.val := by
  funext x
  change fderiv ℝ (φ.val + ψ.val) x (Pi.single j 1) =
    fderiv ℝ φ.val x (Pi.single j 1) + fderiv ℝ ψ.val x (Pi.single j 1)
  rw [fderiv_add (φ.smooth.differentiable (by simp) x) (ψ.smooth.differentiable (by simp) x)]
  rfl

/-- The graph of the zero test is zero. -/
theorem testGraph_zero : testGraph (TestFunction.zero : TestFunction U) = 0 := by
  apply PiLp.ext
  intro k
  rw [PiLp.zero_apply]
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_zero]
    apply Lp.ext
    filter_upwards [(test_memLp (TestFunction.zero : TestFunction U)).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  · simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_succ]
    apply Lp.ext
    filter_upwards [(test_partial_memLp (TestFunction.zero : TestFunction U) j).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x h₁ h₂
    rw [h₁, h₂]
    simp [partialDeriv, TestFunction.zero]

/-- The graph of a sum of tests is the sum of the graphs. -/
theorem testGraph_add (φ ψ : TestFunction U) :
    testGraph (φ.add ψ) = testGraph φ + testGraph ψ := by
  apply PiLp.ext
  intro k
  rw [PiLp.add_apply]
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_zero]
    exact MemLp.toLp_add (test_memLp φ) (test_memLp ψ)
  · simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_succ]
    rw [toLp_congr_fun _ ((test_partial_memLp φ j).add (test_partial_memLp ψ j))
      (partialDeriv_add_test φ ψ j)]
    exact MemLp.toLp_add _ _

/-- The graph of a constant multiple of a test is the multiple of its graph. -/
theorem testGraph_mulSmooth_const (φ : TestFunction U) (c : ℝ) :
    testGraph (φ.mulSmooth (fun _ => c) contDiff_const) = c • testGraph φ := by
  apply PiLp.ext
  intro k
  rw [PiLp.smul_apply]
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_zero]
    apply Lp.ext
    filter_upwards [(test_memLp (φ.mulSmooth (fun _ => c) contDiff_const)).coeFn_toLp,
      Lp.coeFn_smul c ((test_memLp φ).toLp φ.val), (test_memLp φ).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, h₃]
    simp [TestFunction.mulSmooth, smul_eq_mul]
  · simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_succ]
    apply Lp.ext
    filter_upwards [(test_partial_memLp (φ.mulSmooth (fun _ => c) contDiff_const) j).coeFn_toLp,
      Lp.coeFn_smul c ((test_partial_memLp φ j).toLp (partialDeriv j φ.val)),
      (test_partial_memLp φ j).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, h₃, partialDeriv_mulSmooth]
    simp [partialDeriv, smul_eq_mul]

/-- The closure of the supported test graphs, as a submodule of the graph space. -/
def zeroTraceSubmodule (U : Set (Point d)) : Submodule ℝ (H1Product U) where
  carrier := closure (Set.range (testGraph (U := U)))
  add_mem' := by
    intro a b ha hb
    have h : a + b ∈ closure (closure (Set.range (testGraph (U := U)))) :=
      map_mem_closure₂ (f := fun x y : H1Product U => x + y) continuous_add ha hb
        (fun _ ha' _ hb' => by
          obtain ⟨φ, rfl⟩ := ha'
          obtain ⟨ψ, rfl⟩ := hb'
          exact subset_closure ⟨φ.add ψ, testGraph_add φ ψ⟩)
    rwa [closure_closure] at h
  zero_mem' := subset_closure ⟨TestFunction.zero, testGraph_zero⟩
  smul_mem' := by
    intro c x hx
    have h : c • x ∈ closure (closure (Set.range (testGraph (U := U)))) := by
      refine map_mem_closure (continuous_const_smul c) hx ?_
      intro y hy
      obtain ⟨φ, rfl⟩ := hy
      exact subset_closure ⟨φ.mulSmooth (fun _ => c) contDiff_const,
        testGraph_mulSmooth_const φ c⟩
    rwa [closure_closure] at h

theorem mem_zeroTraceSubmodule {w : H1Product U} :
    w ∈ zeroTraceSubmodule U ↔ w ∈ closure (Set.range (testGraph (U := U))) :=
  Iff.rfl

theorem isClosed_zeroTraceSubmodule :
    IsClosed (zeroTraceSubmodule U : Set (H1Product U)) :=
  isClosed_closure

private theorem inner_toLp_toLp' {f g : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x in U, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [Real.inner_apply, hfx, hgx]

private theorem inner_lp_toLp' (f : Lp ℝ 2 (volume.restrict U)) {g : Point d → ℝ}
    (hg : MemLp g 2 (volume.restrict U)) :
    inner ℝ f (hg.toLp g) = ∫ x in U, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hgx
  rw [Real.inner_apply, hgx]

private theorem test_eq_zero_of_notMem (φ : TestFunction U) {x : Point d} (hx : x ∉ U) :
    φ.val x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (φ.supported h))

private theorem test_partial_eq_zero_of_notMem (φ : TestFunction U) (i : Fin d)
    {x : Point d} (hx : x ∉ U) : partialDeriv i φ.val x = 0 :=
  image_eq_zero_of_notMem_tsupport
    (fun h => hx (φ.supported ((tsupport_fderiv_apply_subset ℝ _) h)))

/-- Two supported tests satisfy integration by parts on the domain. -/
theorem setIntegral_test_mul_partialDeriv (φ ψ : TestFunction U) (i : Fin d) :
    (∫ x in U, φ.val x * partialDeriv i ψ.val x) =
      -(∫ x in U, partialDeriv i φ.val x * ψ.val x) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_partial_eq_zero_of_notMem ψ i hx, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_eq_zero_of_notMem ψ hx, mul_zero])]
  have hdφ : Continuous (partialDeriv i φ.val) :=
    ((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hdψ : Continuous (partialDeriv i ψ.val) :=
    ((ψ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have h₁ : Integrable (fun x => φ.val x * partialDeriv i ψ.val x) :=
    (φ.smooth.continuous.mul hdψ).integrable_of_hasCompactSupport
      ((ψ.compact.fderiv_apply ℝ (Pi.single i 1)).mul_left)
  have h₂ : Integrable (fun x => partialDeriv i φ.val x * ψ.val x) :=
    (hdφ.mul ψ.smooth.continuous).integrable_of_hasCompactSupport ψ.compact.mul_left
  have h₃ : Integrable (fun x => φ.val x * ψ.val x) :=
    (φ.smooth.continuous.mul ψ.smooth.continuous).integrable_of_hasCompactSupport
      ψ.compact.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁ h₃
    (fun x _ => φ.smooth.differentiable (by simp) x)
    (fun x _ => ψ.smooth.differentiable (by simp) x)

/-- Every element of the zero-trace closure satisfies the weak derivative identity on the
domain. -/
theorem isWeakPartial_of_mem_zeroTraceSubmodule {w : H1Product U}
    (hw : w ∈ zeroTraceSubmodule U) (i : Fin d) :
    IsWeakPartial U (w 0) (w i.succ) i := by
  intro ψ
  have hp := test_memLp ψ
  have hdp := test_partial_memLp ψ i
  refine ⟨(Lp.memLp (w 0)).integrable_mul hdp, (Lp.memLp (w i.succ)).integrable_mul hp, ?_⟩
  have hc : IsClosed {v : H1Product U |
      inner ℝ (v 0) (hdp.toLp (partialDeriv i ψ.val)) =
        -inner ℝ (v i.succ) (hp.toLp ψ.val)} :=
    isClosed_eq ((PiLp.continuous_apply 2 _ 0).inner continuous_const)
      (((PiLp.continuous_apply 2 _ i.succ).inner continuous_const).neg)
  have hsub : Set.range (testGraph (U := U)) ⊆ {v : H1Product U |
      inner ℝ (v 0) (hdp.toLp (partialDeriv i ψ.val)) =
        -inner ℝ (v i.succ) (hp.toLp ψ.val)} := by
    rintro _ ⟨φ, rfl⟩
    show inner ℝ (testGraph φ 0) (hdp.toLp (partialDeriv i ψ.val)) =
      -inner ℝ (testGraph φ i.succ) (hp.toLp ψ.val)
    simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
    rw [inner_toLp_toLp', inner_toLp_toLp']
    exact setIntegral_test_mul_partialDeriv φ ψ i
  have h : inner ℝ (w 0) (hdp.toLp (partialDeriv i ψ.val)) =
      -inner ℝ (w i.succ) (hp.toLp ψ.val) :=
    closure_minimal hsub hc (mem_zeroTraceSubmodule.mp hw)
  rw [inner_lp_toLp', inner_lp_toLp'] at h
  exact h

private theorem partialDeriv_coord_sub (i : Fin d) (c : ℝ) (x : Point d) :
    partialDeriv i (fun y : Point d => y i - c) x = 1 := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const c).fderiv
  change fderiv ℝ (fun y : Point d => y i - c) x (Pi.single i 1) = 1
  rw [h]
  simp

private theorem poincare_arith {a b n t R : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hR0 : 0 ≤ R)
    (hkey : a ^ 2 = -2 * t) (hCS : |t| ≤ b * n) (hBA : b ≤ R * a) : a ≤ 2 * R * n := by
  have hneg := neg_le_abs t
  have h1 : b * n ≤ R * a * n := mul_le_mul_of_nonneg_right hBA hn
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg zero_le_two hR0) hn
  · nlinarith

/-- Poincaré inequality for a supported test on a domain of width `2R` in the coordinate
`i`. -/
theorem norm_test_le_of_abs_coord_le (i : Fin d) (c R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ U, |x i - c| ≤ R) (φ : TestFunction U) :
    ‖(test_memLp φ).toLp φ.val‖ ≤
      2 * R * ‖(test_partial_memLp φ i).toLp (partialDeriv i φ.val)‖ := by
  have hθs : ContDiff ℝ (⊤ : ℕ∞) (fun y : Point d => y i - c) :=
    (contDiff_apply ℝ ℝ i).sub contDiff_const
  have hdψ : Continuous (partialDeriv i (φ.mulSmooth φ.val φ.smooth).val) :=
    (((φ.mulSmooth φ.val φ.smooth).smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous
  have hdθ : Continuous (partialDeriv i (fun y : Point d => y i - c)) :=
    ((hθs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hIBP : (∫ x, (x i - c) * partialDeriv i (φ.mulSmooth φ.val φ.smooth).val x) =
      -(∫ x, partialDeriv i (fun y : Point d => y i - c) x *
        (φ.mulSmooth φ.val φ.smooth).val x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdθ.mul (φ.mulSmooth φ.val φ.smooth).smooth.continuous).integrable_of_hasCompactSupport
        (φ.mulSmooth φ.val φ.smooth).compact.mul_left)
      ((hθs.continuous.mul hdψ).integrable_of_hasCompactSupport
        (((φ.mulSmooth φ.val φ.smooth).compact.fderiv_apply ℝ (Pi.single i 1)).mul_left))
      ((hθs.continuous.mul (φ.mulSmooth φ.val φ.smooth).smooth.continuous).integrable_of_hasCompactSupport
        (φ.mulSmooth φ.val φ.smooth).compact.mul_left)
      (fun x _ => hθs.differentiable (by simp) x)
      (fun x _ => (φ.mulSmooth φ.val φ.smooth).smooth.differentiable (by simp) x)
  have hl : (fun x : Point d => (x i - c) * partialDeriv i (φ.mulSmooth φ.val φ.smooth).val x) =
      fun x => 2 * ((x i - c) * φ.val x * partialDeriv i φ.val x) := by
    funext x
    rw [partialDeriv_mulSmooth]
    ring
  have hr : (fun x : Point d => partialDeriv i (fun y : Point d => y i - c) x *
      (φ.mulSmooth φ.val φ.smooth).val x) = fun x => φ.val x * φ.val x := by
    funext x
    rw [partialDeriv_coord_sub]
    change 1 * (φ.val x * φ.val x) = _
    ring
  rw [hl, hr, integral_const_mul] at hIBP
  have hAA : (∫ x in U, φ.val x * φ.val x) = ∫ x, φ.val x * φ.val x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_eq_zero_of_notMem φ hx, zero_mul])
  have hBD : (∫ x in U, (x i - c) * φ.val x * partialDeriv i φ.val x) =
      ∫ x, (x i - c) * φ.val x * partialDeriv i φ.val x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_eq_zero_of_notMem φ hx, mul_zero, zero_mul])
  have hB : MemLp (fun x : Point d => (x i - c) * φ.val x) 2 (volume.restrict U) :=
    ((hθs.continuous.mul φ.smooth.continuous).memLp_of_hasCompactSupport
      φ.compact.mul_left).mono_measure Measure.restrict_le_self
  have hinnerA : inner ℝ ((test_memLp φ).toLp φ.val) ((test_memLp φ).toLp φ.val) =
      ∫ x in U, φ.val x * φ.val x :=
    inner_toLp_toLp' _ _
  have hinnerB : inner ℝ (hB.toLp (fun x : Point d => (x i - c) * φ.val x))
      ((test_partial_memLp φ i).toLp (partialDeriv i φ.val)) =
      ∫ x in U, (x i - c) * φ.val x * partialDeriv i φ.val x :=
    inner_toLp_toLp' _ _
  have hkey : ‖(test_memLp φ).toLp φ.val‖ ^ 2 =
      -2 * inner ℝ (hB.toLp (fun x : Point d => (x i - c) * φ.val x))
        ((test_partial_memLp φ i).toLp (partialDeriv i φ.val)) := by
    rw [← real_inner_self_eq_norm_sq, hinnerA, hinnerB, hAA, hBD]
    linarith
  have hBA : ‖hB.toLp (fun x : Point d => (x i - c) * φ.val x)‖ ≤
      R * ‖(test_memLp φ).toLp φ.val‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hB.coeFn_toLp, (test_memLp φ).coeFn_toLp] with x h₁ h₂
    simp only [h₁, h₂, Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ U
    · exact mul_le_mul_of_nonneg_right (hR x hx) (abs_nonneg _)
    · rw [test_eq_zero_of_notMem φ hx, abs_zero, mul_zero, mul_zero]
  exact poincare_arith (norm_nonneg _) (norm_nonneg _) hR0 hkey
    (abs_real_inner_le_norm _ _) hBA

/-- Poincaré inequality on the zero-trace closure for a domain of width `2R` in the
coordinate `i`. -/
theorem norm_le_of_mem_zeroTraceSubmodule (i : Fin d) (c R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ U, |x i - c| ≤ R) {w : H1Product U} (hw : w ∈ zeroTraceSubmodule U) :
    ‖w 0‖ ≤ 2 * R * ‖w i.succ‖ := by
  have hc : IsClosed {v : H1Product U | ‖v 0‖ ≤ 2 * R * ‖v i.succ‖} :=
    isClosed_le (continuous_norm.comp (PiLp.continuous_apply 2 _ 0))
      (continuous_const.mul (continuous_norm.comp (PiLp.continuous_apply 2 _ i.succ)))
  have hsub : Set.range (testGraph (U := U)) ⊆
      {v : H1Product U | ‖v 0‖ ≤ 2 * R * ‖v i.succ‖} := by
    rintro _ ⟨φ, rfl⟩
    show ‖testGraph φ 0‖ ≤ 2 * R * ‖testGraph φ i.succ‖
    simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
    exact norm_test_le_of_abs_coord_le i c R hR0 hR φ
  exact closure_minimal hsub hc (mem_zeroTraceSubmodule.mp hw)

end
end PercolationClusterHomogenization.Continuum
