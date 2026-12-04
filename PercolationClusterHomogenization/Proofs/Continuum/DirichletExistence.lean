import PercolationClusterHomogenization.Proofs.Continuum.ZeroTracePoincare
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedDirichlet

/-!
# Existence and uniqueness of the weak Dirichlet solution

On a domain of bounded width in one coordinate, every Sobolev datum has a weakly
harmonic graph with the same trace, and that graph is unique almost everywhere. The
solution subtracts from the datum the zero-trace graph whose gradient is the orthogonal
projection of the datum gradient onto the zero-trace gradients. The Poincaré inequality
makes the space of zero-trace gradients closed and identifies the projection with the
gradient of a zero-trace graph.

For the homogenized matrix of supercritical unit-bond percolation this gives the
homogenized Dirichlet solution on every triadic open cube.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set LatticeProb.Percolation Rigidity.Percolation
open scoped ENNReal

noncomputable section

variable {d : ℕ} {U : Set (Point d)}

/-- The gradient coordinates of an L² graph, as a continuous linear map. -/
def graphGradientL (U : Set (Point d)) : H1Product U →L[ℝ] GradientL2 U where
  toFun := graphGradient
  map_add' v w := by
    ext i
    rfl
  map_smul' c v := by
    ext i
    rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 _ i.succ)

theorem graphGradientL_apply (w : H1Product U) : graphGradientL U w = graphGradient w :=
  rfl

/-- The squared graph norm splits into the value and the gradient. -/
theorem norm_sq_eq_value_add_graphGradient (w : H1Product U) :
    ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖graphGradient w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ w, PiLp.norm_sq_eq_of_L2 _ (graphGradient w), Fin.sum_univ_succ]
  rfl

/-- On a domain of width `2R` in one coordinate, a zero-trace graph is bounded by its
gradient. -/
theorem norm_le_graphGradient_of_mem_zeroTraceSubmodule (i : Fin d) (c R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ U, |x i - c| ≤ R) {w : H1Product U} (hw : w ∈ zeroTraceSubmodule U) :
    ‖w‖ ≤ (2 * R + 1) * ‖graphGradient w‖ := by
  have hP := norm_le_of_mem_zeroTraceSubmodule i c R hR0 hR hw
  have hi : ‖w i.succ‖ ≤ ‖graphGradient w‖ := by
    have hsq : ‖w i.succ‖ ^ 2 ≤ ‖graphGradient w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ (graphGradient w)]
      exact Finset.single_le_sum (f := fun j => ‖graphGradient w j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h1 : ‖w 0‖ ≤ 2 * R * ‖graphGradient w‖ :=
    hP.trans (mul_le_mul_of_nonneg_left hi (mul_nonneg zero_le_two hR0))
  have h2 : ‖w 0‖ * ‖w 0‖ ≤ (2 * R * ‖graphGradient w‖) * (2 * R * ‖graphGradient w‖) :=
    mul_le_mul h1 h1 (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hR0) (norm_nonneg _))
  have hsplit := norm_sq_eq_value_add_graphGradient w
  have hg := norm_nonneg (graphGradient w)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) hg)).mp
  nlinarith [mul_nonneg hR0 (sq_nonneg ‖graphGradient w‖)]

/-- The gradients of zero-trace graphs. -/
def zeroTraceGradient (U : Set (Point d)) : zeroTraceSubmodule U →L[ℝ] GradientL2 U :=
  (graphGradientL U).comp (zeroTraceSubmodule U).subtypeL

theorem zeroTraceGradient_apply (w : zeroTraceSubmodule U) :
    zeroTraceGradient U w = graphGradient (w : H1Product U) :=
  rfl

/-- The difference of weak derivative pairs is a weak derivative pair. -/
theorem IsWeakPartial.sub {u v g k : Point d → ℝ} {i : Fin d}
    (hu : IsWeakPartial U u g i) (hv : IsWeakPartial U v k i) :
    IsWeakPartial U (fun x => u x - v x) (fun x => g x - k x) i := by
  intro φ
  obtain ⟨h₁, h₂, h₃⟩ := hu φ
  obtain ⟨k₁, k₂, k₃⟩ := hv φ
  have i₁ : Integrable (fun x => (u x - v x) * partialDeriv i φ.val x) (volume.restrict U) :=
    (h₁.sub k₁).congr (Filter.Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  have i₂ : Integrable (fun x => (g x - k x) * φ.val x) (volume.restrict U) :=
    (h₂.sub k₂).congr (Filter.Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  refine ⟨i₁, i₂, ?_⟩
  have e₁ : (∫ x in U, (u x - v x) * partialDeriv i φ.val x) =
      (∫ x in U, u x * partialDeriv i φ.val x) - ∫ x in U, v x * partialDeriv i φ.val x := by
    rw [← integral_sub h₁ k₁]
    congr 1
    funext x
    ring
  have e₂ : (∫ x in U, (g x - k x) * φ.val x) =
      (∫ x in U, g x * φ.val x) - ∫ x in U, k x * φ.val x := by
    rw [← integral_sub h₂ k₂]
    congr 1
    funext x
    ring
  rw [e₁, e₂, h₃, k₃]
  ring

/-- Subtracting a zero-trace graph from a Sobolev graph. -/
def WeakW1.subZeroTrace (f : WeakW1 U 2) (w : H1Product U)
    (hw : w ∈ zeroTraceSubmodule U) : WeakW1 U 2 where
  value := fun x => f.value x - w 0 x
  grad := fun j x => f.grad j x - w j.succ x
  value_memLp := f.value_memLp.sub (Lp.memLp _)
  grad_memLp := fun j => (f.grad_memLp j).sub (Lp.memLp _)
  weak_grad := fun j => (f.weak_grad j).sub (isWeakPartial_of_mem_zeroTraceSubmodule hw j)

theorem graph_subZeroTrace (f : WeakW1 U 2) (w : H1Product U)
    (hw : w ∈ zeroTraceSubmodule U) : graph (f.subZeroTrace w hw) = graph f - w := by
  apply PiLp.ext
  intro k
  rw [PiLp.sub_apply]
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [graph, WithLp.ofLp_toLp, Fin.cons_zero]
    apply Lp.ext
    filter_upwards [(f.subZeroTrace w hw).value_memLp.coeFn_toLp,
      Lp.coeFn_sub (f.value_memLp.toLp f.value) (w 0), f.value_memLp.coeFn_toLp]
      with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.sub_apply, h₃]
    rfl
  · simp only [graph, WithLp.ofLp_toLp, Fin.cons_succ]
    apply Lp.ext
    filter_upwards [((f.subZeroTrace w hw).grad_memLp j).coeFn_toLp,
      Lp.coeFn_sub ((f.grad_memLp j).toLp (f.grad j)) (w j.succ),
      (f.grad_memLp j).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.sub_apply, h₃]
    rfl

/-- **Existence of the weak Dirichlet solution.** On a domain of bounded width in one
coordinate, every Sobolev datum has a graph with the same trace that solves the scalar
equation against every zero-trace graph. -/
theorem exists_sameTrace_isScalarHarmonic (i : Fin d) (c R : ℝ)
    (hR : ∀ x ∈ U, |x i - c| ≤ R) (a : ℝ) (f : WeakW1 U 2) :
    ∃ v : WeakW1 U 2, SameTrace v f ∧ IsScalarHarmonic a v := by
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hR' : ∀ x ∈ U, |x i - c| ≤ max R 0 := fun x hx => (hR x hx).trans (le_max_left _ _)
  have hK : 0 ≤ 2 * max R 0 + 1 := add_nonneg (mul_nonneg zero_le_two hR0) zero_le_one
  have hbound : ∀ w : zeroTraceSubmodule U,
      ‖w‖ ≤ ((⟨2 * max R 0 + 1, hK⟩ : NNReal) : ℝ) * ‖zeroTraceGradient U w‖ :=
    fun w => norm_le_graphGradient_of_mem_zeroTraceSubmodule i c (max R 0) hR0 hR' w.2
  haveI : IsClosed (zeroTraceSubmodule U : Set (H1Product U)) := isClosed_zeroTraceSubmodule
  haveI : CompleteSpace (zeroTraceSubmodule U) := inferInstance
  have hanti := (zeroTraceGradient U).antilipschitz_of_bound hbound
  have hclosed : IsClosed (Set.range (zeroTraceGradient U)) :=
    hanti.isClosed_range (zeroTraceGradient U).uniformContinuous
  haveI : IsClosed (LinearMap.range (zeroTraceGradient U :
      zeroTraceSubmodule U →ₗ[ℝ] GradientL2 U) : Set (GradientL2 U)) := by
    rw [LinearMap.coe_range]
    exact hclosed
  haveI : (LinearMap.range (zeroTraceGradient U :
      zeroTraceSubmodule U →ₗ[ℝ] GradientL2 U)).HasOrthogonalProjection := inferInstance
  obtain ⟨P, hPS, hperp⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K := LinearMap.range (zeroTraceGradient U : zeroTraceSubmodule U →ₗ[ℝ] GradientL2 U))
    (graphGradient (graph f))
  obtain ⟨h, hh⟩ := LinearMap.mem_range.mp hPS
  have hP : graphGradient (h : H1Product U) = P := hh
  refine ⟨f.subZeroTrace h h.2, ?_, ?_⟩
  · change graph (f.subZeroTrace h h.2) - graph f ∈ closure (Set.range (testGraph (U := U)))
    rw [graph_subZeroTrace, sub_sub_cancel_left]
    exact mem_zeroTraceSubmodule.mp (neg_mem h.2)
  · intro w hw
    have hmem : graphGradient w ∈ LinearMap.range (zeroTraceGradient U :
        zeroTraceSubmodule U →ₗ[ℝ] GradientL2 U) :=
      LinearMap.mem_range.mpr ⟨⟨w, mem_zeroTraceSubmodule.mpr hw⟩, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ _).mp hperp _ hmem
    rw [graph_subZeroTrace, graphGradient_sub, hP, real_inner_comm, h0, mul_zero]

/-- **Uniqueness of the weak Dirichlet solution.** Two solutions with the same trace have
the same graph. -/
theorem graph_eq_of_sameTrace_isScalarHarmonic (i : Fin d) (c R : ℝ)
    (hR : ∀ x ∈ U, |x i - c| ≤ R) {a : ℝ} (ha : a ≠ 0) {v₁ v₂ f : WeakW1 U 2}
    (h₁ : SameTrace v₁ f) (h₂ : SameTrace v₂ f)
    (hv₁ : IsScalarHarmonic a v₁) (hv₂ : IsScalarHarmonic a v₂) :
    graph v₁ = graph v₂ := by
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hR' : ∀ x ∈ U, |x i - c| ≤ max R 0 := fun x hx => (hR x hx).trans (le_max_left _ _)
  have hD : graph v₁ - graph v₂ ∈ zeroTraceSubmodule U := by
    have h := sub_mem (mem_zeroTraceSubmodule.mpr h₁) (mem_zeroTraceSubmodule.mpr h₂)
    rwa [sub_sub_sub_cancel_right] at h
  have z₁ : inner ℝ (graphGradient (graph v₁)) (graphGradient (graph v₁ - graph v₂)) = 0 :=
    (mul_eq_zero.mp (hv₁ _ (mem_zeroTraceSubmodule.mp hD))).resolve_left ha
  have z₂ : inner ℝ (graphGradient (graph v₂)) (graphGradient (graph v₁ - graph v₂)) = 0 :=
    (mul_eq_zero.mp (hv₂ _ (mem_zeroTraceSubmodule.mp hD))).resolve_left ha
  have hG : graphGradient (graph v₁ - graph v₂) =
      graphGradient (graph v₁) - graphGradient (graph v₂) :=
    graphGradient_sub _ _
  have hself : inner ℝ (graphGradient (graph v₁ - graph v₂))
      (graphGradient (graph v₁ - graph v₂)) = 0 := by
    rw [show inner ℝ (graphGradient (graph v₁ - graph v₂))
        (graphGradient (graph v₁ - graph v₂)) =
        inner ℝ (graphGradient (graph v₁) - graphGradient (graph v₂))
          (graphGradient (graph v₁ - graph v₂)) by rw [hG]]
    rw [inner_sub_left, z₁, z₂, sub_zero]
  have hzero : graphGradient (graph v₁ - graph v₂) = 0 := inner_self_eq_zero.mp hself
  have hb := norm_le_graphGradient_of_mem_zeroTraceSubmodule i c (max R 0) hR0 hR' hD
  rw [hzero, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

/-- Two solutions with the same trace agree almost everywhere, with their gradients. -/
theorem ae_eq_of_sameTrace_isScalarHarmonic (i : Fin d) (c R : ℝ)
    (hR : ∀ x ∈ U, |x i - c| ≤ R) {a : ℝ} (ha : a ≠ 0) {v₁ v₂ f : WeakW1 U 2}
    (h₁ : SameTrace v₁ f) (h₂ : SameTrace v₂ f)
    (hv₁ : IsScalarHarmonic a v₁) (hv₂ : IsScalarHarmonic a v₂) :
    v₁.value =ᵐ[volume.restrict U] v₂.value ∧
      ∀ j, v₁.grad j =ᵐ[volume.restrict U] v₂.grad j := by
  have hg := graph_eq_of_sameTrace_isScalarHarmonic i c R hR ha h₁ h₂ hv₁ hv₂
  have h0 := congrArg (fun w : H1Product U => w 0) hg
  simp only [graph, WithLp.ofLp_toLp, Fin.cons_zero] at h0
  refine ⟨(MemLp.toLp_eq_toLp_iff _ _).mp h0, fun j => ?_⟩
  have hj := congrArg (fun w : H1Product U => w j.succ) hg
  simp only [graph, WithLp.ofLp_toLp, Fin.cons_succ] at hj
  exact (MemLp.toLp_eq_toLp_iff _ _).mp hj

private theorem homogenized_integral_eq {σ : ℝ} {prob : unitInterval}
    (hA : cubeAhom (d := d) prob = σ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (v : WeakW1 U 2) (w : H1Product U) :
    (∫ x in U, ∑ i, (w i.succ) x * ∑ j, cubeAhom (d := d) prob i j * v.grad j x) =
      σ * inner ℝ (graphGradient (graph v)) (graphGradient w) := by
  rw [graph_gradient_inner_eq_integrals, hA]
  have hi : ∀ i, Integrable (fun x => (w i.succ) x * v.grad i x) (volume.restrict U) :=
    fun i => graph_gradient_product_integrable v w i i
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hdiag (i : Fin d) :
      (∑ j : Fin d, if i = j then σ * v.grad j x else 0) = σ * v.grad i x := by
    classical
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hji
      rw [if_neg (Ne.symm hji)]
    · simp
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, hdiag]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem abs_coord_sub_le_of_mem_triadicOpenCube {m : ℕ} {corner : Point d}
    (i : Fin d) {x : Point d} (hx : x ∈ triadicOpenCube m corner) :
    |x i - (corner i + ((3 : ℝ) ^ m - 1) / 2)| ≤ ((3 : ℝ) ^ m - 1) / 2 := by
  obtain ⟨h₁, h₂⟩ := hx i
  rw [abs_le]
  constructor <;> linarith

/-- **The homogenized Dirichlet solution exists.** For supercritical unit-bond
percolation in dimension `d ≥ 2`, every datum on a triadic open cube has a graph with the
same trace solving the homogenized equation against every zero-trace graph. -/
theorem exists_sameTrace_isHomogenizedHarmonic [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) (m : ℕ) (corner : Point d)
    (f : WeakW1 (triadicOpenCube m corner) 2) :
    ∃ v : WeakW1 (triadicOpenCube m corner) 2, SameTrace v f ∧ IsHomogenizedHarmonic prob v := by
  obtain ⟨σ, -, hA⟩ := exists_cubeAhom_eq_smul_one hd hpc
  have h0d : 0 < d := by omega
  obtain ⟨v, hvt, hv⟩ := exists_sameTrace_isScalarHarmonic (⟨0, h0d⟩ : Fin d)
    (corner ⟨0, h0d⟩ + ((3 : ℝ) ^ m - 1) / 2) (((3 : ℝ) ^ m - 1) / 2)
    (fun x hx => abs_coord_sub_le_of_mem_triadicOpenCube _ hx) 1 f
  refine ⟨v, hvt, fun w hw => ?_⟩
  rw [homogenized_integral_eq hA v w]
  have h := hv w hw
  rw [one_mul] at h
  rw [h, mul_zero]

/-- **The homogenized Dirichlet solution is unique.** Two solutions with the same trace
agree almost everywhere on the cube, with their gradients. -/
theorem ae_eq_of_sameTrace_isHomogenizedHarmonic [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) (m : ℕ)
    (corner : Point d) {v₁ v₂ f : WeakW1 (triadicOpenCube m corner) 2}
    (h₁ : SameTrace v₁ f) (h₂ : SameTrace v₂ f)
    (hv₁ : IsHomogenizedHarmonic prob v₁) (hv₂ : IsHomogenizedHarmonic prob v₂) :
    v₁.value =ᵐ[volume.restrict (triadicOpenCube m corner)] v₂.value ∧
      ∀ j, v₁.grad j =ᵐ[volume.restrict (triadicOpenCube m corner)] v₂.grad j := by
  have h0d : 0 < d := by omega
  obtain ⟨a₁, ha₁, hs₁⟩ := isScalarHarmonic_of_isHomogenizedHarmonic hd hpc v₁ hv₁
  obtain ⟨a₂, ha₂, hs₂⟩ := isScalarHarmonic_of_isHomogenizedHarmonic hd hpc v₂ hv₂
  have hs₁' : IsScalarHarmonic 1 v₁ := fun w hw => by
    rw [one_mul]
    exact (mul_eq_zero.mp (hs₁ w hw)).resolve_left ha₁.ne'
  have hs₂' : IsScalarHarmonic 1 v₂ := fun w hw => by
    rw [one_mul]
    exact (mul_eq_zero.mp (hs₂ w hw)).resolve_left ha₂.ne'
  exact ae_eq_of_sameTrace_isScalarHarmonic (⟨0, h0d⟩ : Fin d)
    (corner ⟨0, h0d⟩ + ((3 : ℝ) ^ m - 1) / 2) (((3 : ℝ) ^ m - 1) / 2)
    (fun x hx => abs_coord_sub_le_of_mem_triadicOpenCube _ hx) one_ne_zero h₁ h₂ hs₁' hs₂'

end
end PercolationClusterHomogenization.Continuum
