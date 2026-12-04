import PercolationClusterHomogenization.Proofs.Continuum.WeakComparison
import PercolationClusterHomogenization.Proofs.Continuum.WeylLemma
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedSolutionSmooth
import PercolationClusterHomogenization.Proofs.Continuum.SmoothSobolevGraph

/-!
# Continuity up to the boundary of the Dirichlet solution with a smooth datum

Let `F` be smooth with compact support and `v` a weak solution of `c Δv = 0` on a triadic
open cube with the trace of `F`. With `K ≥ |ΔF|` on the cube, the barriers
`bᵢ(x) = (K/2)(xᵢ - aᵢ)(aᵢ + L - xᵢ)`, which satisfy `Δbᵢ = -K`, give
`|v - F| ≤ bᵢ` almost everywhere by the weak comparison principle. The smooth
representative of `v` inside the cube therefore extends continuously to the closed cube by
`F` on its boundary.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A coordinate derivative of a function of one coordinate. -/
theorem partialDeriv_comp_apply {β : ℝ → ℝ} (hβ : Differentiable ℝ β) (i j : Fin d)
    (x : Point d) :
    partialDeriv j (fun y : Point d => β (y i)) x =
      (Pi.single j (1 : ℝ) : Point d) i * deriv β (x i) := by
  have h := ((hβ (x i)).hasDerivAt).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  change fderiv ℝ (β ∘ fun y : Point d => y i) x (Pi.single j 1) = _
  rw [h.fderiv]
  change deriv β (x i) * (Pi.single j (1 : ℝ) : Point d) i = _
  ring

/-- The Laplacian of a function of one coordinate. -/
theorem sum_partialDeriv_partialDeriv_comp_apply {β : ℝ → ℝ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (i : Fin d) (x : Point d) :
    ∑ j, partialDeriv j (partialDeriv j (fun y : Point d => β (y i))) x =
      deriv (deriv β) (x i) := by
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hβ'd : Differentiable ℝ (deriv β) :=
    (contDiff_infty_iff_deriv.mp hβ).2.differentiable (by simp)
  have hstep (j : Fin d) : partialDeriv j (partialDeriv j (fun y : Point d => β (y i))) x =
      (Pi.single j (1 : ℝ) : Point d) i * ((Pi.single j (1 : ℝ) : Point d) i *
        deriv (deriv β) (x i)) := by
    have hfun : partialDeriv j (fun y : Point d => β (y i)) =
        fun y => (fun t => (Pi.single j (1 : ℝ) : Point d) i * deriv β t) (y i) := by
      funext y
      exact partialDeriv_comp_apply hβd i j y
    rw [hfun, partialDeriv_comp_apply (hβ'd.const_mul _) i j x,
      deriv_const_mul _ (hβ'd (x i))]
  simp_rw [hstep]
  simp [Pi.single_apply]

private theorem deriv_barrier (K c L : ℝ) :
    deriv (fun t : ℝ => K / 2 * ((t - c) * (c + L - t))) =
      fun t => K / 2 * (2 * c + L - 2 * t) := by
  funext t
  have h : HasDerivAt (fun t : ℝ => K / 2 * ((t - c) * (c + L - t)))
      (K / 2 * (1 * (c + L - t) + (t - c) * (-1))) t :=
    (((hasDerivAt_id t).sub_const c).mul ((hasDerivAt_id t).const_sub (c + L))).const_mul
      (K / 2)
  rw [h.deriv]
  ring

private theorem deriv_deriv_barrier (K c L t : ℝ) :
    deriv (deriv (fun t : ℝ => K / 2 * ((t - c) * (c + L - t)))) t = -K := by
  rw [deriv_barrier]
  have h : HasDerivAt (fun t : ℝ => K / 2 * (2 * c + L - 2 * t)) (K / 2 * (-(2 * 1))) t :=
    (((hasDerivAt_id t).const_mul 2).const_sub (2 * c + L)).const_mul (K / 2)
  rw [h.deriv]
  ring

private theorem sum_integral_le_of_harmonic {m : ℕ} {a : Point d} {F b : Point d → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hb : ContDiff ℝ (⊤ : ℕ∞) b) {K : ℝ}
    (hΔb : ∀ x, ∑ j, partialDeriv j (partialDeriv j b) x = -K)
    {s : ℝ} (hs : ∀ x ∈ triadicOpenCube m a,
      s * ∑ j, partialDeriv j (partialDeriv j F) x ≤ K)
    {c : ℝ} (hc : c ≠ 0) {v : WeakW1 (triadicOpenCube m a) 2} (hv : IsScalarHarmonic c v)
    {E : H1Product (triadicOpenCube m a)}
    (hEj : ∀ j : Fin d, (E j.succ : Point d → ℝ) =ᵐ[volume.restrict (triadicOpenCube m a)]
      fun x => s * (v.grad j x - partialDeriv j F x))
    {W : H1Product (triadicOpenCube m a)} (hW : W ∈ zeroTraceSubmodule (triadicOpenCube m a))
    (hW0 : ∀ᵐ x ∂(volume.restrict (triadicOpenCube m a)), 0 ≤ W 0 x) :
    ∑ j, ∫ x in triadicOpenCube m a, W j.succ x * (E j.succ x - partialDeriv j b x) ≤ 0 := by
  have hUm : MeasurableSet (triadicOpenCube m a) := (isOpen_triadicOpenCube m a).measurableSet
  haveI := isFiniteMeasure_triadicOpenCube m a
  have hPF (j : Fin d) : MemLp (partialDeriv j F) 2 (volume.restrict (triadicOpenCube m a)) :=
    memLp_two_of_continuous_triadicOpenCube
      ((hF.continuous_fderiv (by simp)).clm_apply continuous_const) m a
  have hPb (j : Fin d) : MemLp (partialDeriv j b) 2 (volume.restrict (triadicOpenCube m a)) :=
    memLp_two_of_continuous_triadicOpenCube
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const) m a
  have hPPF : Continuous (fun x => ∑ j, partialDeriv j (partialDeriv j F) x) := by
    refine continuous_finsetSum _ fun j _ => ?_
    have hPj : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv j F) :=
      (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    exact ((hPj.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hΔF : MemLp (fun x => ∑ j, partialDeriv j (partialDeriv j F) x) 2
      (volume.restrict (triadicOpenCube m a)) :=
    memLp_two_of_continuous_triadicOpenCube hPPF m a
  have hA : ∑ j, ∫ x in triadicOpenCube m a, W j.succ x * v.grad j x = 0 := by
    have h := hv W (mem_zeroTraceSubmodule.mp hW)
    rw [graph_gradient_inner_eq_integrals] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  have hB := sum_integral_mul_partialDeriv_eq hF hW
  have hC := sum_integral_mul_partialDeriv_eq hb hW
  simp_rw [hΔb] at hC
  have hsplit (j : Fin d) : ∫ x in triadicOpenCube m a, W j.succ x * (E j.succ x -
      partialDeriv j b x) = s * (∫ x in triadicOpenCube m a, W j.succ x * v.grad j x) -
        s * (∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j F x) -
          ∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j b x := by
    have hi1 : Integrable (fun x => W j.succ x * v.grad j x)
        (volume.restrict (triadicOpenCube m a)) :=
      (Lp.memLp (W j.succ)).integrable_mul (v.grad_memLp j)
    have hi2 : Integrable (fun x => W j.succ x * partialDeriv j F x)
        (volume.restrict (triadicOpenCube m a)) :=
      (Lp.memLp (W j.succ)).integrable_mul (hPF j)
    have hi3 : Integrable (fun x => W j.succ x * partialDeriv j b x)
        (volume.restrict (triadicOpenCube m a)) :=
      (Lp.memLp (W j.succ)).integrable_mul (hPb j)
    calc ∫ x in triadicOpenCube m a, W j.succ x * (E j.succ x - partialDeriv j b x)
        = ∫ x in triadicOpenCube m a, (s * (W j.succ x * v.grad j x) -
            s * (W j.succ x * partialDeriv j F x)) - W j.succ x * partialDeriv j b x := by
          apply integral_congr_ae
          filter_upwards [hEj j] with x hx
          rw [hx]
          ring
      _ = (∫ x in triadicOpenCube m a, (s * (W j.succ x * v.grad j x) -
            s * (W j.succ x * partialDeriv j F x))) -
            ∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j b x :=
          integral_sub ((hi1.const_mul s).sub (hi2.const_mul s)) hi3
      _ = ((∫ x in triadicOpenCube m a, s * (W j.succ x * v.grad j x)) -
            ∫ x in triadicOpenCube m a, s * (W j.succ x * partialDeriv j F x)) -
            ∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j b x := by
          rw [integral_sub (hi1.const_mul s) (hi2.const_mul s)]
      _ = s * (∫ x in triadicOpenCube m a, W j.succ x * v.grad j x) -
            s * (∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j F x) -
            ∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j b x := by
          rw [integral_const_mul, integral_const_mul]
  have htot : ∑ j, ∫ x in triadicOpenCube m a, W j.succ x * (E j.succ x - partialDeriv j b x) =
      s * (∑ j, ∫ x in triadicOpenCube m a, W j.succ x * v.grad j x) -
        s * (∑ j, ∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j F x) -
          ∑ j, ∫ x in triadicOpenCube m a, W j.succ x * partialDeriv j b x := by
    rw [Finset.sum_congr rfl fun j _ => hsplit j]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [htot, hA, hB, hC]
  have hW0i : Integrable (fun x => W 0 x) (volume.restrict (triadicOpenCube m a)) :=
    (Lp.memLp (W 0)).integrable one_le_two
  have hWF : Integrable (fun x => W 0 x * ∑ j, partialDeriv j (partialDeriv j F) x)
      (volume.restrict (triadicOpenCube m a)) := (Lp.memLp (W 0)).integrable_mul hΔF
  have hneg : ∫ x in triadicOpenCube m a, W 0 x * (s * (∑ j, partialDeriv j (partialDeriv j F) x)
      - K) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hW0, ae_restrict_mem hUm] with x hx hxU
    exact mul_nonpos_of_nonneg_of_nonpos hx (by linarith [hs x hxU])
  have heq : ∫ x in triadicOpenCube m a, W 0 x * (s * (∑ j, partialDeriv j (partialDeriv j F) x)
      - K) = s * (∫ x in triadicOpenCube m a, W 0 x * ∑ j, partialDeriv j (partialDeriv j F) x) -
        K * ∫ x in triadicOpenCube m a, W 0 x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hWF.const_mul s)
      (hW0i.const_mul K)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hWK : ∫ x in triadicOpenCube m a, W 0 x * -K = -(K * ∫ x in triadicOpenCube m a, W 0 x) := by
    rw [← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hWK]
  linarith [heq, hneg]

/-- The Sobolev graph of a smooth compactly supported function on a triadic cube. -/
abbrev cubeSmoothGraph (m : ℕ) (a : Point d) (F : Point d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) : WeakW1 (triadicOpenCube m a) 2 :=
  smoothSobolevGraph (triadicOpenCube m a) (isOpen_triadicOpenCube m a).measurableSet 2 F hF hFc

/-- **The barrier estimate.** -/
theorem ae_abs_sub_le_barrier (hd : 0 < d) {m : ℕ} {a : Point d} {F : Point d → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x ∈ triadicOpenCube m a, |∑ j, partialDeriv j (partialDeriv j F) x| ≤ K)
    {c : ℝ} (hc : c ≠ 0) {v : WeakW1 (triadicOpenCube m a) 2} (hv : IsScalarHarmonic c v)
    (ht : SameTrace v (cubeSmoothGraph m a F hF hFc)) (i : Fin d) :
    ∀ᵐ x ∂(volume.restrict (triadicOpenCube m a)),
      |v.value x - F x| ≤ K / 2 * ((x i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x i)) := by
  have hβ : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => K / 2 * ((t - a i) * (a i + ((3 : ℝ) ^ m - 1) - t))) := by fun_prop
  have hb : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : Point d => K / 2 * ((y i - a i) * (a i + ((3 : ℝ) ^ m - 1) - y i))) :=
    hβ.comp (contDiff_apply ℝ ℝ i)
  have hb0 : ∀ x ∈ triadicOpenCube m a,
      0 ≤ K / 2 * ((x i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x i)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx i
    exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hΔb : ∀ x, ∑ j, partialDeriv j (partialDeriv j
      (fun y : Point d => K / 2 * ((y i - a i) * (a i + ((3 : ℝ) ^ m - 1) - y i)))) x = -K := by
    intro x
    rw [sum_partialDeriv_partialDeriv_comp_apply
      (β := fun t : ℝ => K / 2 * ((t - a i) * (a i + ((3 : ℝ) ^ m - 1) - t))) hβ i x,
      deriv_deriv_barrier]
  have hE : graph v - graph (cubeSmoothGraph m a F hF hFc) ∈
      zeroTraceSubmodule (triadicOpenCube m a) :=
    mem_zeroTraceSubmodule.mpr ht
  have hE' : graph (cubeSmoothGraph m a F hF hFc) - graph v ∈
      zeroTraceSubmodule (triadicOpenCube m a) := by
    have h := neg_mem hE
    rwa [neg_sub] at h
  have hc0 (j : Fin d) : ((graph v - graph (cubeSmoothGraph m a F hF hFc)) j.succ :
      Point d → ℝ) =ᵐ[volume.restrict (triadicOpenCube m a)]
        fun x => 1 * (v.grad j x - partialDeriv j F x) := by
    filter_upwards [Lp.coeFn_sub (graph v j.succ) (graph (cubeSmoothGraph m a F hF hFc) j.succ),
      (v.grad_memLp j).coeFn_toLp,
      ((cubeSmoothGraph m a F hF hFc).grad_memLp j).coeFn_toLp] with x h1 h2 h3
    rw [PiLp.sub_apply, h1, Pi.sub_apply]
    change ((v.grad_memLp j).toLp (v.grad j)) x -
      (((cubeSmoothGraph m a F hF hFc).grad_memLp j).toLp
        ((cubeSmoothGraph m a F hF hFc).grad j)) x = 1 * (v.grad j x - partialDeriv j F x)
    rw [h2, h3, one_mul]
    rfl
  have hc1 (j : Fin d) : ((graph (cubeSmoothGraph m a F hF hFc) - graph v) j.succ :
      Point d → ℝ) =ᵐ[volume.restrict (triadicOpenCube m a)]
        fun x => (-1) * (v.grad j x - partialDeriv j F x) := by
    filter_upwards [Lp.coeFn_sub (graph (cubeSmoothGraph m a F hF hFc) j.succ) (graph v j.succ),
      (v.grad_memLp j).coeFn_toLp,
      ((cubeSmoothGraph m a F hF hFc).grad_memLp j).coeFn_toLp] with x h1 h2 h3
    rw [PiLp.sub_apply, h1, Pi.sub_apply]
    change (((cubeSmoothGraph m a F hF hFc).grad_memLp j).toLp
        ((cubeSmoothGraph m a F hF hFc).grad j)) x - ((v.grad_memLp j).toLp (v.grad j)) x =
      (-1) * (v.grad j x - partialDeriv j F x)
    rw [h2, h3]
    change partialDeriv j F x - v.grad j x = _
    ring
  have hup := ae_le_of_sum_integral_nonpos hd hE hb hb0 fun W hW hW0 =>
    sum_integral_le_of_harmonic hF hb hΔb (s := 1)
      (fun x hx => by rw [one_mul]; exact (le_abs_self _).trans (hK x hx)) hc hv hc0 hW hW0
  have hlo := ae_le_of_sum_integral_nonpos hd hE' hb hb0 fun W hW hW0 =>
    sum_integral_le_of_harmonic hF hb hΔb (s := -1)
      (fun x hx => by rw [neg_one_mul]; exact (neg_le_abs _).trans (hK x hx)) hc hv hc1 hW hW0
  filter_upwards [hup, hlo, Lp.coeFn_sub (graph v 0) (graph (cubeSmoothGraph m a F hF hFc) 0),
    Lp.coeFn_sub (graph (cubeSmoothGraph m a F hF hFc) 0) (graph v 0), v.value_memLp.coeFn_toLp,
    (cubeSmoothGraph m a F hF hFc).value_memLp.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
  have e1 : (graph v - graph (cubeSmoothGraph m a F hF hFc)) 0 x = v.value x - F x := by
    rw [PiLp.sub_apply, h3, Pi.sub_apply]
    change (v.value_memLp.toLp v.value) x - ((cubeSmoothGraph m a F hF hFc).value_memLp.toLp
      (cubeSmoothGraph m a F hF hFc).value) x = _
    rw [h5, h6]
    rfl
  have e2 : (graph (cubeSmoothGraph m a F hF hFc) - graph v) 0 x = F x - v.value x := by
    rw [PiLp.sub_apply, h4, Pi.sub_apply]
    change ((cubeSmoothGraph m a F hF hFc).value_memLp.toLp
      (cubeSmoothGraph m a F hF hFc).value) x - (v.value_memLp.toLp v.value) x = _
    rw [h5, h6]
    rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Continuity up to the boundary.** A weak solution of `c Δv = 0` on a triadic open cube
with the trace of a smooth compactly supported `F` agrees almost everywhere with a function
that is smooth and harmonic on the open cube, continuous on the closed cube and equal to `F`
off the open cube. -/
theorem exists_continuousOn_closure_of_sameTrace (hd : 0 < d) {m : ℕ} {a : Point d}
    {F : Point d → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) {c : ℝ}
    (hc : c ≠ 0) {v : WeakW1 (triadicOpenCube m a) 2} (hv : IsScalarHarmonic c v)
    (ht : SameTrace v (cubeSmoothGraph m a F hF hFc)) :
    ∃ u : Point d → ℝ, ContinuousOn u (closure (triadicOpenCube m a)) ∧
      (∀ x, x ∉ triadicOpenCube m a → u x = F x) ∧
      v.value =ᵐ[volume.restrict (triadicOpenCube m a)] u ∧
      ContDiffOn ℝ (⊤ : ℕ∞) u (triadicOpenCube m a) ∧
      ∀ x ∈ triadicOpenCube m a, ∑ i, partialDeriv i (partialDeriv i u) x = 0 := by
  classical
  have hUo : IsOpen (triadicOpenCube m a) := isOpen_triadicOpenCube m a
  have hUm : MeasurableSet (triadicOpenCube m a) := hUo.measurableSet
  have hclos : closure (triadicOpenCube m a) ⊆
      Set.pi univ fun i => Icc (a i) (a i + ((3 : ℝ) ^ m - 1)) :=
    closure_minimal (fun x hx i _ => ⟨(hx i).1.le, (hx i).2.le⟩)
      (isClosed_set_pi fun i _ => isClosed_Icc)
  have hΔc : Continuous (fun x => ∑ j, partialDeriv j (partialDeriv j F) x) := by
    refine continuous_finsetSum _ fun j _ => ?_
    have hPj : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv j F) :=
      (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    exact ((hPj.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨K, hK⟩ := (isCompact_univ_pi fun i =>
    isCompact_Icc (a := a i) (b := a i + ((3 : ℝ) ^ m - 1))).exists_bound_of_continuousOn
      hΔc.continuousOn
  have hK' : ∀ x ∈ triadicOpenCube m a,
      |∑ j, partialDeriv j (partialDeriv j F) x| ≤ max K 0 := by
    intro x hx
    have h := hK x (fun i _ => ⟨(hx i).1.le, (hx i).2.le⟩)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨h, hsm, hharm, hae⟩ := exists_contDiffOn_ae_eq_of_isScalarHarmonic hUo
    (volume_triadicOpenCube_ne_top m a) hc hv
  have hbc (i : Fin d) : Continuous fun x : Point d =>
      max K 0 / 2 * ((x i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x i)) := by fun_prop
  have hbar (i : Fin d) : ∀ x ∈ triadicOpenCube m a,
      |h x - F x| ≤ max K 0 / 2 * ((x i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x i)) := by
    have hae_i := ae_abs_sub_le_barrier hd hF hFc (le_max_right K 0) hK' hc hv ht i
    by_contra hcon
    simp only [not_forall, not_le, exists_prop] at hcon
    obtain ⟨x₀, hx₀U, hx₀⟩ := hcon
    have hSo : IsOpen (triadicOpenCube m a ∩ (fun x => |h x - F x| -
        max K 0 / 2 * ((x i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x i))) ⁻¹' Ioi 0) :=
      ContinuousOn.isOpen_inter_preimage
        (((hsm.continuousOn.sub hF.continuous.continuousOn).abs).sub (hbc i).continuousOn)
        hUo isOpen_Ioi
    have hpos := hSo.measure_pos volume ⟨x₀, hx₀U, show 0 < |h x₀ - F x₀| -
      max K 0 / 2 * ((x₀ i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x₀ i)) by linarith⟩
    have hnull : volume.restrict (triadicOpenCube m a) {x | ¬ x ∉ triadicOpenCube m a ∩
        (fun x => |h x - F x| - max K 0 / 2 * ((x i - a i) *
          (a i + ((3 : ℝ) ^ m - 1) - x i))) ⁻¹' Ioi 0} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae_i, hae] with x h1 h2
      rintro ⟨-, hx⟩
      simp only [mem_preimage, mem_Ioi] at hx
      rw [h2] at h1
      linarith
    simp only [not_not, setOf_mem_eq] at hnull
    rw [Measure.restrict_apply (hSo.measurableSet), inter_eq_left.mpr inter_subset_left] at hnull
    exact (ne_of_gt hpos) hnull
  refine ⟨(triadicOpenCube m a).piecewise h F, ?_, fun x hx => piecewise_eq_of_notMem _ _ _ hx,
    ?_, hsm.congr fun x hx => piecewise_eq_of_mem _ _ _ hx, fun x₀ hx₀ => ?_⟩
  · intro x₀ hx₀
    by_cases hx₀U : x₀ ∈ triadicOpenCube m a
    · have heq : h =ᶠ[𝓝 x₀] (triadicOpenCube m a).piecewise h F := by
        filter_upwards [hUo.mem_nhds hx₀U] with x hx
        rw [piecewise_eq_of_mem _ _ _ hx]
      exact ((hsm.continuousOn.continuousAt (hUo.mem_nhds hx₀U)).congr heq).continuousWithinAt
    · have hbox := hclos hx₀
      have hnot : ¬ ∀ i, a i < x₀ i ∧ x₀ i < a i + ((3 : ℝ) ^ m - 1) := hx₀U
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      have hi0 : max K 0 / 2 * ((x₀ i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x₀ i)) = 0 := by
        have hb := hbox i (mem_univ i)
        rcases lt_or_eq_of_le hb.1 with hlt | heq
        · have hge : ¬ x₀ i < a i + ((3 : ℝ) ^ m - 1) := fun h' => hi ⟨hlt, h'⟩
          have h2 : a i + ((3 : ℝ) ^ m - 1) - x₀ i = 0 := by
            linarith [hb.2, not_lt.mp hge]
          rw [h2, mul_zero, mul_zero]
        · rw [← heq, sub_self, zero_mul, mul_zero]
      have hsq : Tendsto (fun x => (triadicOpenCube m a).piecewise h F x - F x)
          (𝓝[closure (triadicOpenCube m a)] x₀) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun x => max K 0 / 2 *
          ((x i - a i) * (a i + ((3 : ℝ) ^ m - 1) - x i))) _ (𝓝 0))
        · filter_upwards [self_mem_nhdsWithin] with x hx
          rw [Real.norm_eq_abs]
          by_cases hxU : x ∈ triadicOpenCube m a
          · rw [piecewise_eq_of_mem _ _ _ hxU]
            exact hbar i x hxU
          · rw [piecewise_eq_of_notMem _ _ _ hxU, sub_self, abs_zero]
            have hb := hclos hx i (mem_univ i)
            exact mul_nonneg (div_nonneg (le_max_right K 0) zero_le_two)
              (mul_nonneg (by linarith [hb.1]) (by linarith [hb.2]))
        · have h := ((hbc i).tendsto x₀).mono_left
            (nhdsWithin_le_nhds (s := closure (triadicOpenCube m a)))
          rwa [hi0] at h
      have hF' := (hF.continuous.tendsto x₀).mono_left
        (nhdsWithin_le_nhds (s := closure (triadicOpenCube m a)))
      have hsum := hF'.add hsq
      rw [add_zero] at hsum
      show Tendsto _ _ (𝓝 ((triadicOpenCube m a).piecewise h F x₀))
      rw [piecewise_eq_of_notMem _ _ _ hx₀U]
      exact hsum.congr fun x => add_sub_cancel _ _
  · filter_upwards [hae, ae_restrict_mem hUm] with x h1 hx
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact h1
  · have he : (triadicOpenCube m a).piecewise h F =ᶠ[𝓝 x₀] h := by
      filter_upwards [hUo.mem_nhds hx₀] with x hx
      rw [piecewise_eq_of_mem _ _ _ hx]
    have he1 (i : Fin d) : partialDeriv i ((triadicOpenCube m a).piecewise h F) =ᶠ[𝓝 x₀]
        partialDeriv i h :=
      he.eventuallyEq_nhds.mono fun y hy =>
        congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1)) (hy.fderiv_eq (𝕜 := ℝ))
    have he2 (i : Fin d) : partialDeriv i (partialDeriv i ((triadicOpenCube m a).piecewise h F))
        x₀ = partialDeriv i (partialDeriv i h) x₀ :=
      congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1)) ((he1 i).fderiv_eq (𝕜 := ℝ))
    simp_rw [he2]
    exact hharm x₀ hx₀

end
end PercolationClusterHomogenization.Continuum
