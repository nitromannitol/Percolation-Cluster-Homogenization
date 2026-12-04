import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceTruncation

/-!
# A weak comparison principle on a triadic cube

Integration by parts against zero-trace graphs: for smooth `H`,
`Σᵢ ∫ Wᵢ ∂ᵢH = -∫ W₀ ΔH` for every graph `W` in the zero-trace closure.

Comparison: if `E` lies in the zero-trace closure, `b` is smooth and nonnegative on the cube,
and `Σᵢ ∫ Wᵢ (Eᵢ - ∂ᵢb) ≤ 0` for every nonnegative zero-trace graph `W`, then `E ≤ b` almost
everywhere. The truncation `W = θ(E - b)` with the smooth transition `θ` gives
`∫ θ'(E - b) |∇E - ∇b|² ≤ 0`, so `∇W = 0`, hence `W = 0` by the Poincaré inequality.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem inner_toLp_toLp_cube {U : Set (Point d)} {f g : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x in U, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [Real.inner_apply, hfx, hgx]

private theorem inner_lp_toLp_cube {U : Set (Point d)} (f : Lp ℝ 2 (volume.restrict U))
    {g : Point d → ℝ} (hg : MemLp g 2 (volume.restrict U)) :
    inner ℝ f (hg.toLp g) = ∫ x in U, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hgx
  rw [Real.inner_apply, hgx]

/-- Integration by parts of a supported test against a smooth function on the domain. -/
private theorem setIntegral_partialDeriv_test_mul {U : Set (Point d)} (φ : TestFunction U)
    {H : Point d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (i : Fin d) :
    (∫ x in U, partialDeriv i φ.val x * partialDeriv i H x) =
      -∫ x in U, φ.val x * partialDeriv i (partialDeriv i H) x := by
  have hφ0 : ∀ x, x ∉ U → φ.val x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (φ.supported h))
  have hdφ0 : ∀ x, x ∉ U → partialDeriv i φ.val x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport
      (fun h => hx (φ.supported ((tsupport_fderiv_apply_subset ℝ _) h)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hdφ0 x hx, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hφ0 x hx, zero_mul])]
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i H) :=
    (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdφ : Continuous (partialDeriv i φ.val) :=
    ((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hdPi : Continuous (partialDeriv i (partialDeriv i H)) :=
    ((hPi.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have h₁ : Integrable (fun x => partialDeriv i φ.val x * partialDeriv i H x) :=
    (hdφ.mul hPi.continuous).integrable_of_hasCompactSupport
      ((φ.compact.fderiv_apply ℝ (Pi.single i 1)).mul_right)
  have h₂ : Integrable (fun x => φ.val x * partialDeriv i (partialDeriv i H) x) :=
    (φ.smooth.continuous.mul hdPi).integrable_of_hasCompactSupport φ.compact.mul_right
  have h₃ : Integrable (fun x => φ.val x * partialDeriv i H x) :=
    (φ.smooth.continuous.mul hPi.continuous).integrable_of_hasCompactSupport
      φ.compact.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := φ.val) (g := partialDeriv i H) (v := Pi.single i 1) h₁ h₂ h₃
    (fun x _ => φ.smooth.differentiable (by simp) x)
    (fun x _ => hPi.differentiable (by simp) x)
  change (∫ x, φ.val x * partialDeriv i (partialDeriv i H) x) =
    -∫ x, partialDeriv i φ.val x * partialDeriv i H x at h
  rw [h, neg_neg]

/-- **Integration by parts against zero-trace graphs** on a triadic open cube. -/
theorem sum_integral_mul_partialDeriv_eq {m : ℕ} {a : Point d} {H : Point d → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) {W : H1Product (triadicOpenCube m a)}
    (hW : W ∈ zeroTraceSubmodule (triadicOpenCube m a)) :
    ∑ i, ∫ x in triadicOpenCube m a, W i.succ x * partialDeriv i H x =
      -∫ x in triadicOpenCube m a, W 0 x * ∑ i, partialDeriv i (partialDeriv i H) x := by
  have hPi (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i H) :=
    (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hPPi (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i (partialDeriv i H)) :=
    ((hPi i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hm1 (i : Fin d) : MemLp (partialDeriv i H) 2 (volume.restrict (triadicOpenCube m a)) :=
    memLp_two_of_continuous_triadicOpenCube (hPi i).continuous m a
  have hΔ : MemLp (fun x => ∑ i, partialDeriv i (partialDeriv i H) x) 2
      (volume.restrict (triadicOpenCube m a)) :=
    memLp_two_of_continuous_triadicOpenCube
      (continuous_finsetSum _ fun i _ => (hPPi i).continuous) m a
  have hc : IsClosed {V : H1Product (triadicOpenCube m a) |
      ∑ i, inner ℝ (V i.succ) ((hm1 i).toLp (partialDeriv i H)) =
        -inner ℝ (V 0) (hΔ.toLp (fun x => ∑ i, partialDeriv i (partialDeriv i H) x))} :=
    isClosed_eq (continuous_finsetSum _ fun i _ =>
        (PiLp.continuous_apply 2 _ i.succ).inner continuous_const)
      ((PiLp.continuous_apply 2 _ 0).inner continuous_const).neg
  have hsub : Set.range (testGraph (U := triadicOpenCube m a)) ⊆
      {V : H1Product (triadicOpenCube m a) |
        ∑ i, inner ℝ (V i.succ) ((hm1 i).toLp (partialDeriv i H)) =
          -inner ℝ (V 0) (hΔ.toLp (fun x => ∑ i, partialDeriv i (partialDeriv i H) x))} := by
    rintro _ ⟨φ, rfl⟩
    show ∑ i, inner ℝ (testGraph φ i.succ) ((hm1 i).toLp (partialDeriv i H)) =
      -inner ℝ (testGraph φ 0) (hΔ.toLp (fun x => ∑ i, partialDeriv i (partialDeriv i H) x))
    simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
    rw [inner_toLp_toLp_cube]
    simp_rw [inner_toLp_toLp_cube]
    simp_rw [setIntegral_partialDeriv_test_mul φ hH]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum]
    · congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [Finset.mul_sum]
    · intro i _
      exact (test_memLp φ).integrable_mul (memLp_two_of_continuous_triadicOpenCube
        (hPPi i).continuous m a)
  have h : W ∈ {V : H1Product (triadicOpenCube m a) |
      ∑ i, inner ℝ (V i.succ) ((hm1 i).toLp (partialDeriv i H)) =
        -inner ℝ (V 0) (hΔ.toLp (fun x => ∑ i, partialDeriv i (partialDeriv i H) x))} :=
    closure_minimal hsub hc (mem_zeroTraceSubmodule.mp hW)
  have h' : ∑ i, inner ℝ (W i.succ) ((hm1 i).toLp (partialDeriv i H)) =
      -inner ℝ (W 0) (hΔ.toLp (fun x => ∑ i, partialDeriv i (partialDeriv i H) x)) := h
  simp_rw [inner_lp_toLp_cube] at h'
  exact h'

private theorem abs_coord_sub_le_cube {m : ℕ} {a : Point d} (i : Fin d) {x : Point d}
    (hx : x ∈ triadicOpenCube m a) :
    |x i - (a i + ((3 : ℝ) ^ m - 1) / 2)| ≤ ((3 : ℝ) ^ m - 1) / 2 := by
  obtain ⟨h₁, h₂⟩ := hx i
  rw [abs_le]
  constructor <;> linarith

/-- **Weak comparison principle on a triadic cube.** -/
theorem ae_le_of_sum_integral_nonpos (hd : 0 < d) {m : ℕ} {a : Point d}
    {E : H1Product (triadicOpenCube m a)} (hE : E ∈ zeroTraceSubmodule (triadicOpenCube m a))
    {b : Point d → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hb0 : ∀ x ∈ triadicOpenCube m a, 0 ≤ b x)
    (hineq : ∀ W ∈ zeroTraceSubmodule (triadicOpenCube m a),
      (∀ᵐ x ∂(volume.restrict (triadicOpenCube m a)), 0 ≤ W 0 x) →
      ∑ i, ∫ x in triadicOpenCube m a, W i.succ x * (E i.succ x - partialDeriv i b x) ≤ 0) :
    ∀ᵐ x ∂(volume.restrict (triadicOpenCube m a)), E 0 x ≤ b x := by
  obtain ⟨C, -, hC⟩ := exists_smoothTransition_deriv_bound
  have hGs : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨W, hW, hW0, hWi⟩ := exists_truncation_mem_zeroTraceSubmodule hE hb hb0 hGs
    (fun s hs => Real.smoothTransition.zero_of_nonpos hs) hC
  have hbd (j : Fin d) : MemLp (partialDeriv j b) 2 (volume.restrict (triadicOpenCube m a)) :=
    memLp_two_of_continuous_triadicOpenCube
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const) m a
  have hEj (j : Fin d) : MemLp (fun x => E j.succ x - partialDeriv j b x) 2
      (volume.restrict (triadicOpenCube m a)) := (Lp.memLp (E j.succ)).sub (hbd j)
  have hpos : ∀ᵐ x ∂(volume.restrict (triadicOpenCube m a)), 0 ≤ W 0 x := by
    filter_upwards [hW0] with x hx
    rw [hx]
    exact Real.smoothTransition.nonneg _
  have h := hineq W hW hpos
  have hint (j : Fin d) : Integrable (fun x => W j.succ x * (E j.succ x - partialDeriv j b x))
      (volume.restrict (triadicOpenCube m a)) := (Lp.memLp (W j.succ)).integrable_mul (hEj j)
  have hnn (j : Fin d) : 0 ≤ᵐ[volume.restrict (triadicOpenCube m a)]
      (fun x => W j.succ x * (E j.succ x - partialDeriv j b x)) := by
    filter_upwards [hWi j] with x hx
    rw [Pi.zero_apply, hx, mul_assoc, ← sq]
    exact mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (sq_nonneg _)
  have hzero (j : Fin d) : ∫ x in triadicOpenCube m a,
      W j.succ x * (E j.succ x - partialDeriv j b x) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun j _ => integral_nonneg_of_ae (hnn j))).mp
      (le_antisymm h (Finset.sum_nonneg fun j _ => integral_nonneg_of_ae (hnn j)))
    exact hall j (Finset.mem_univ j)
  have hWz (j : Fin d) : W j.succ = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg_ae (hnn j) (hint j)).mp (hzero j)
    apply Lp.ext
    filter_upwards [hae, hWi j, Lp.coeFn_zero ℝ 2 (volume.restrict (triadicOpenCube m a))]
      with x h1 h2 h3
    rw [h3]
    simp only [Pi.zero_apply] at h1 ⊢
    rw [h2] at h1 ⊢
    have h4 : deriv Real.smoothTransition (E 0 x - b x) * (E j.succ x - partialDeriv j b x) *
        (E j.succ x - partialDeriv j b x) = 0 := by linarith [h1]
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · rw [h5, mul_zero]
  have hgrad : graphGradient W = 0 := by
    apply PiLp.ext
    intro j
    rw [PiLp.zero_apply]
    exact hWz j
  have hnorm := norm_le_graphGradient_of_mem_zeroTraceSubmodule (⟨0, hd⟩ : Fin d)
    (a ⟨0, hd⟩ + ((3 : ℝ) ^ m - 1) / 2) (max (((3 : ℝ) ^ m - 1) / 2) 0) (le_max_right _ _)
    (fun x hx => (abs_coord_sub_le_cube _ hx).trans (le_max_left _ _)) hW
  rw [hgrad, norm_zero, mul_zero] at hnorm
  have hW00 : W = 0 := norm_le_zero_iff.mp hnorm
  filter_upwards [hW0, Lp.coeFn_zero ℝ 2 (volume.restrict (triadicOpenCube m a))] with x h1 h2
  have h3 : Real.smoothTransition (E 0 x - b x) = 0 := by
    rw [← h1, hW00]
    exact h2
  linarith [Real.smoothTransition.zero_iff_nonpos.mp h3]

end
end PercolationClusterHomogenization.Continuum
