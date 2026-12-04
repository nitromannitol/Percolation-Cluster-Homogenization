import PercolationClusterHomogenization.Proofs.Continuum.DirichletExistence
import PercolationClusterHomogenization.Proofs.Continuum.SmoothCubeCutoff
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev

/-!
# Truncation in the zero-trace closure on a triadic cube

Let `E` lie in the zero-trace closure on a triadic open cube, let `b` be smooth and
nonnegative on the cube, and let `G` be smooth with bounded derivative and `G = 0` on
`(-∞, 0]`. Then the graph `(G(E - b), G'(E - b) (∇E - ∇b))` lies in the zero-trace closure.

The supported tests `φₙ → E` give the tests `θₙ G(φₙ - b)`, where `θₙ` is a smooth cutoff
equal to one on the support of `φₙ`; on the cube they agree with `G(φₙ - b)`. Along a
subsequence with `φₙ → E` almost everywhere, their graphs converge by the Lipschitz bound for
`G` and dominated convergence for `G'`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- Continuous functions are square integrable on a triadic open cube. -/
theorem memLp_two_of_continuous_triadicOpenCube {f : Point d → ℝ} (hf : Continuous f)
    (m : ℕ) (a : Point d) : MemLp f 2 (volume.restrict (triadicOpenCube m a)) := by
  haveI := isFiniteMeasure_triadicOpenCube m a
  have hK : IsCompact (Set.pi univ fun i => Icc (a i) (a i + ((3 : ℝ) ^ m - 1))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (isOpen_triadicOpenCube m a).measurableSet] with x hx
  exact hC x (fun i _ => ⟨(hx i).1.le, (hx i).2.le⟩)

private theorem update_mem_closedBall (x : Point d) (i : Fin d) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ)
    (hs : |s| ≤ δ) : Function.update x i (x i + s) ∈ closedBall x δ := by
  rw [mem_closedBall, dist_pi_le_iff hδ]
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [Real.dist_eq] using hs
  · simp [Function.update_of_ne hj, hδ]

/-- Smooth cutoffs equal to one on a compact subset of a triadic open cube. -/
theorem exists_cutoff_triadicOpenCube {m : ℕ} {a : Point d} {K : Set (Point d)}
    (hK : IsCompact K) (hKU : K ⊆ triadicOpenCube m a) :
    ∃ θ : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ triadicOpenCube m a ∧ (∀ x ∈ K, θ x = 1) ∧
      ∀ x, θ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_triadicOpenCube m a) hKU
  have htsupp := tsupport_smoothCubeCutoff_subset (fun i => a i + δ)
    ((3 : ℝ) ^ m - 1 - 2 * δ) hδ
  refine ⟨smoothCubeCutoff (fun i => a i + δ) ((3 : ℝ) ^ m - 1 - 2 * δ) δ,
    smoothCubeCutoff_smooth _ _ _,
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure htsupp,
    ?_, ?_, smoothCubeCutoff_mem_Icc _ _ _⟩
  · intro x hx i
    have hi := htsupp hx i (mem_univ i)
    simp only [mem_Icc] at hi
    constructor <;> linarith [hi.1, hi.2]
  · intro x hx
    apply smoothCubeCutoff_eq_one hδ
    intro i
    have hball : closedBall x δ ⊆ triadicOpenCube m a :=
      (closedBall_subset_cthickening hx δ).trans hsub
    have hlo := hball (update_mem_closedBall x i hδ.le (-δ)
      (by rw [abs_neg, abs_of_pos hδ])) i
    have hhi := hball (update_mem_closedBall x i hδ.le δ (by rw [abs_of_pos hδ])) i
    simp only [Function.update_self] at hlo hhi
    show a i + δ < x i ∧ x i < a i + δ + ((3 : ℝ) ^ m - 1 - 2 * δ)
    constructor <;> linarith [hlo.1, hhi.2]

private theorem deriv_eq_zero_of_nonpos {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG0 : ∀ s, s ≤ 0 → G s = 0) {s : ℝ} (hs : s ≤ 0) : deriv G s = 0 := by
  have hneg : ∀ t, t < 0 → deriv G t = 0 := by
    intro t ht
    have h : G =ᶠ[𝓝 t] fun _ => 0 := (eventually_lt_nhds ht).mono fun u hu => hG0 u hu.le
    rw [h.deriv_eq]
    simp
  rcases hs.lt_or_eq with hs | hs
  · exact hneg s hs
  · subst hs
    have hc : Continuous (deriv G) := hG.continuous_deriv (by simp)
    have hlim : Tendsto (deriv G) (𝓝[<] 0) (𝓝 (deriv G 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[<] 0] deriv G :=
      eventually_nhdsWithin_of_forall fun t (ht : t < 0) => (hneg t ht).symm
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)

private theorem abs_sub_le_of_deriv_le {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {L : ℝ}
    (hGL : ∀ s, |deriv G s| ≤ L) (s t : ℝ) : |G s - G t| ≤ L * |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := G) (C := L)
    (fun x _ => hG.differentiable (by simp) x)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hGL x) (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs] using h

/-- A smooth function times a cutoff supported in the domain is a supported test. -/
private def cutTest {U : Set (Point d)} (θ : Point d → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθU : tsupport θ ⊆ U) (g : Point d → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : TestFunction U where
  val := θ * g
  smooth := hθ.mul hg
  compact := hθc.mul_right
  supported := tsupport_mul_subset_left.trans hθU

private theorem cutTest_val {U : Set (Point d)} (φ : TestFunction U)
    {θ b : Point d → ℝ} (hθ1 : ∀ x ∈ tsupport φ.val, θ x = 1)
    (hb0 : ∀ x ∈ U, 0 ≤ b x) {G : ℝ → ℝ} (hG0 : ∀ s, s ≤ 0 → G s = 0)
    {y : Point d} (hy : y ∈ U) :
    θ y * G (φ.val y - b y) = G (φ.val y - b y) := by
  by_cases hyφ : y ∈ tsupport φ.val
  · rw [hθ1 y hyφ, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hyφ, zero_sub, hG0 _ (by linarith [hb0 y hy]),
      mul_zero]

private theorem cutTest_partialDeriv {U : Set (Point d)} (hUo : IsOpen U)
    (φ : TestFunction U) {θ b : Point d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ1 : ∀ x ∈ tsupport φ.val, θ x = 1)
    (hθI : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hb0 : ∀ x ∈ U, 0 ≤ b x) {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG0 : ∀ s, s ≤ 0 → G s = 0) (j : Fin d) {y : Point d} (hy : y ∈ U) :
    partialDeriv j (θ * fun z => G (φ.val z - b z)) y =
      deriv G (φ.val y - b y) * (partialDeriv j φ.val y - partialDeriv j b y) := by
  by_cases hyφ : y ∈ tsupport φ.val
  · have hmax : IsLocalMax θ y :=
      Eventually.of_forall fun z => (hθI z).2.trans_eq (hθ1 y hyφ).symm
    have hθd : fderiv ℝ θ y = 0 := hmax.fderiv_eq_zero
    have hh : HasFDerivAt (fun z => φ.val z - b z)
        (fderiv ℝ φ.val y - fderiv ℝ b y) y :=
      ((φ.smooth.differentiable (by simp)) y).hasFDerivAt.sub
        ((hb.differentiable (by simp)) y).hasFDerivAt
    have hgd : HasFDerivAt (fun z => G (φ.val z - b z))
        (deriv G (φ.val y - b y) • (fderiv ℝ φ.val y - fderiv ℝ b y)) y :=
      ((hG.differentiable (by simp)) (φ.val y - b y)).hasDerivAt.comp_hasFDerivAt y hh
    have hprod : HasFDerivAt (fun z => θ z * G (φ.val z - b z))
        (θ y • (deriv G (φ.val y - b y) • (fderiv ℝ φ.val y - fderiv ℝ b y)) +
          G (φ.val y - b y) • fderiv ℝ θ y) y :=
      ((hθ.differentiable (by simp)) y).hasFDerivAt.mul hgd
    change fderiv ℝ (fun z => θ z * G (φ.val z - b z)) y (Pi.single j 1) = _
    rw [hprod.fderiv, hθd, hθ1 y hyφ]
    simp [partialDeriv]
  · have hev : (θ * fun z => G (φ.val z - b z)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hy,
        (isClosed_tsupport φ.val).isOpen_compl.mem_nhds hyφ] with z hz hzφ
      have hφz : φ.val z = 0 := image_eq_zero_of_notMem_tsupport hzφ
      simp only [Pi.mul_apply, hφz, zero_sub]
      rw [hG0 _ (by linarith [hb0 z hz]), mul_zero]
    have hφy : φ.val y = 0 := image_eq_zero_of_notMem_tsupport hyφ
    change fderiv ℝ (θ * fun z => G (φ.val z - b z)) y (Pi.single j 1) = _
    rw [hev.fderiv_eq, hφy, zero_sub, deriv_eq_zero_of_nonpos hG hG0 (by linarith [hb0 y hy]),
      zero_mul]
    simp

private theorem truncation_aux {U : Set (Point d)} (hUo : IsOpen U)
    [IsFiniteMeasure (volume.restrict U)]
    (hcut : ∀ K : Set (Point d), IsCompact K → K ⊆ U →
      ∃ θ : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
        tsupport θ ⊆ U ∧ (∀ x ∈ K, θ x = 1) ∧ ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hmem : ∀ f : Point d → ℝ, Continuous f → MemLp f 2 (volume.restrict U))
    {E : H1Product U} (hE : E ∈ zeroTraceSubmodule U)
    {b : Point d → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hb0 : ∀ x ∈ U, 0 ≤ b x)
    {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : ∀ s, s ≤ 0 → G s = 0) {L : ℝ}
    (hGL : ∀ s, |deriv G s| ≤ L) :
    ∃ W ∈ zeroTraceSubmodule U,
      (W 0 : Point d → ℝ) =ᵐ[volume.restrict U] (fun x => G (E 0 x - b x)) ∧
      ∀ i : Fin d, (W i.succ : Point d → ℝ) =ᵐ[volume.restrict U]
        (fun x => deriv G (E 0 x - b x) * (E i.succ x - partialDeriv i b x)) := by
  have hUm : MeasurableSet U := hUo.measurableSet
  have hG'c : Continuous (deriv G) := hG.continuous_deriv (by simp)
  have hlip := abs_sub_le_of_deriv_le hG hGL
  have hbv : MemLp b 2 (volume.restrict U) := hmem b hb.continuous
  have hbd (j : Fin d) : MemLp (partialDeriv j b) 2 (volume.restrict U) :=
    hmem _ ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hE0 : MemLp (fun x => E 0 x - b x) 2 (volume.restrict U) := (Lp.memLp (E 0)).sub hbv
  have hEj (j : Fin d) :
      MemLp (fun x => E j.succ x - partialDeriv j b x) 2 (volume.restrict U) :=
    (Lp.memLp (E j.succ)).sub (hbd j)
  have hW0 : MemLp (fun x => G (E 0 x - b x)) 2 (volume.restrict U) := by
    refine hE0.of_le_mul (c := L)
      (hG.continuous.comp_aestronglyMeasurable hE0.aestronglyMeasurable) ?_
    filter_upwards with x
    have h := hlip (E 0 x - b x) 0
    rw [hG0 0 le_rfl, sub_zero, sub_zero] at h
    simpa only [Real.norm_eq_abs] using h
  have hWj (j : Fin d) : MemLp (fun x => deriv G (E 0 x - b x) *
      (E j.succ x - partialDeriv j b x)) 2 (volume.restrict U) := by
    refine (hEj j).of_le_mul (c := L)
      ((hG'c.comp_aestronglyMeasurable hE0.aestronglyMeasurable).mul
        (hEj j).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hGL _) (abs_nonneg _)
  refine ⟨WithLp.toLp 2 (Fin.cons (hW0.toLp _) fun j => (hWj j).toLp _), ?_, ?_, ?_⟩
  rotate_left
  · show ⇑(hW0.toLp (fun x => G (E 0 x - b x))) =ᵐ[volume.restrict U] _
    exact hW0.coeFn_toLp
  · intro i
    show ⇑((hWj i).toLp (fun x => deriv G (E 0 x - b x) *
      (E i.succ x - partialDeriv i b x))) =ᵐ[volume.restrict U] _
    exact (hWj i).coeFn_toLp
  rw [mem_zeroTraceSubmodule]
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp (mem_zeroTraceSubmodule.mp hE)
  choose φ hφ using hx
  have hcoord (i : Fin (d + 1)) : Tendsto (fun n => x n i) atTop (𝓝 (E i)) := by
    have hcont : Continuous (fun w : H1Product U => w i) := PiLp.continuous_apply 2 _ i
    exact (hcont.tendsto E).comp hlim
  have hc0 : Tendsto (fun n => (test_memLp (φ n)).toLp (φ n).val) atTop (𝓝 (E 0)) := by
    refine (hcoord 0).congr fun n => ?_
    rw [← hφ n]
    rfl
  have hcj (j : Fin d) : Tendsto (fun n => (test_partial_memLp (φ n) j).toLp
      (partialDeriv j (φ n).val)) atTop (𝓝 (E j.succ)) := by
    refine (hcoord j.succ).congr fun n => ?_
    rw [← hφ n]
    rfl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hc0).exists_seq_tendsto_ae
  have hae' : ∀ᵐ y ∂(volume.restrict U),
      Tendsto (fun i => (φ (ns i)).val y) atTop (𝓝 (E 0 y)) := by
    filter_upwards [hae, ae_all_iff.mpr fun i => (test_memLp (φ (ns i))).coeFn_toLp]
      with y hy hy'
    exact hy.congr fun i => hy' i
  choose θ hθs hθc hθU hθ1 hθI using fun k =>
    hcut (tsupport (φ (ns k)).val) (φ (ns k)).compact (φ (ns k)).supported
  let ψ : ℕ → TestFunction U := fun k =>
    cutTest (θ k) (hθs k) (hθc k) (hθU k) (fun z => G ((φ (ns k)).val z - b z))
      (hG.comp ((φ (ns k)).smooth.sub hb))
  have hval (k : ℕ) (y : Point d) (hy : y ∈ U) :
      (ψ k).val y = G ((φ (ns k)).val y - b y) :=
    cutTest_val (φ (ns k)) (hθ1 k) hb0 hG0 hy
  have hder (k : ℕ) (j : Fin d) (y : Point d) (hy : y ∈ U) :
      partialDeriv j (ψ k).val y = deriv G ((φ (ns k)).val y - b y) *
        (partialDeriv j (φ (ns k)).val y - partialDeriv j b y) :=
    cutTest_partialDeriv hUo (φ (ns k)) (hθs k) (hθ1 k) (hθI k) hb hb0 hG hG0 j hy
  refine mem_closure_of_tendsto (f := fun k => testGraph (ψ k)) (b := atTop) ?_
    (Eventually.of_forall fun k => ⟨ψ k, rfl⟩)
  simp only [testGraph]
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k => L * ‖(test_memLp (φ (ns k))).toLp (φ (ns k)).val - E 0‖)
      (fun k => norm_nonneg _) (fun k => ?_) ?_
    · apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub ((test_memLp (ψ k)).toLp (ψ k).val) (hW0.toLp _),
        (test_memLp (ψ k)).coeFn_toLp, hW0.coeFn_toLp,
        Lp.coeFn_sub ((test_memLp (φ (ns k))).toLp (φ (ns k)).val) (E 0),
        (test_memLp (φ (ns k))).coeFn_toLp, ae_restrict_mem hUm] with y h1 h2 h3 h4 h5 hy
      simp only [h1, Pi.sub_apply, h2, h3, h4, h5, hval k y hy, Real.norm_eq_abs]
      have h := hlip ((φ (ns k)).val y - b y) (E 0 y - b y)
      rwa [show (φ (ns k)).val y - b y - (E 0 y - b y) = (φ (ns k)).val y - E 0 y by ring] at h
    · have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hc0.comp hns.tendsto_atTop)).const_mul L
      rw [mul_zero] at h
      exact h
  · simp only [Fin.cons_succ]
    have hF1 (k : ℕ) : MemLp (fun y => deriv G ((φ (ns k)).val y - b y) *
        (partialDeriv j (φ (ns k)).val y - E j.succ y)) 2 (volume.restrict U) := by
      have hd : MemLp (fun y => partialDeriv j (φ (ns k)).val y - E j.succ y) 2
          (volume.restrict U) := (test_partial_memLp (φ (ns k)) j).sub (Lp.memLp _)
      refine hd.of_le_mul (c := L) ((hG'c.comp_aestronglyMeasurable
        (((φ (ns k)).smooth.continuous.sub hb.continuous).aestronglyMeasurable)).mul
          hd.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hGL _) (abs_nonneg _)
    have hF2 (k : ℕ) : MemLp (fun y => (deriv G ((φ (ns k)).val y - b y) -
        deriv G (E 0 y - b y)) * (E j.succ y - partialDeriv j b y)) 2 (volume.restrict U) := by
      refine (hEj j).of_le_mul (c := 2 * L) (((hG'c.comp_aestronglyMeasurable
        (((φ (ns k)).smooth.continuous.sub hb.continuous).aestronglyMeasurable)).sub
          (hG'c.comp_aestronglyMeasurable hE0.aestronglyMeasurable)).mul
            (hEj j).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 := hGL ((φ (ns k)).val y - b y)
      have h2 := hGL (E 0 y - b y)
      have h3 := abs_sub (deriv G ((φ (ns k)).val y - b y)) (deriv G (E 0 y - b y))
      linarith
    have hsplit (k : ℕ) : (test_partial_memLp (ψ k) j).toLp (partialDeriv j (ψ k).val) -
        (hWj j).toLp _ = (hF1 k).toLp _ + (hF2 k).toLp _ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((test_partial_memLp (ψ k) j).toLp
          (partialDeriv j (ψ k).val)) ((hWj j).toLp _),
        (test_partial_memLp (ψ k) j).coeFn_toLp, (hWj j).coeFn_toLp,
        Lp.coeFn_add ((hF1 k).toLp _) ((hF2 k).toLp _), (hF1 k).coeFn_toLp,
        (hF2 k).coeFn_toLp, ae_restrict_mem hUm] with y h1 h2 h3 h4 h5 h6 hy
      simp only [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, h5, h6, hder k j y hy]
      ring
    have hn1 (k : ℕ) : ‖(hF1 k).toLp _‖ ≤ L * ‖(test_partial_memLp (φ (ns k)) j).toLp
        (partialDeriv j (φ (ns k)).val) - E j.succ‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hF1 k).coeFn_toLp, Lp.coeFn_sub ((test_partial_memLp (φ (ns k)) j).toLp
          (partialDeriv j (φ (ns k)).val)) (E j.succ),
        (test_partial_memLp (φ (ns k)) j).coeFn_toLp] with y h1 h2 h3
      simp only [h1, h2, Pi.sub_apply, h3, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hGL _) (abs_nonneg _)
    have hsq : Tendsto (fun k => ∫ y in U, ((deriv G ((φ (ns k)).val y - b y) -
        deriv G (E 0 y - b y)) * (E j.succ y - partialDeriv j b y)) ^ 2) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
        (F := fun k y => ((deriv G ((φ (ns k)).val y - b y) - deriv G (E 0 y - b y)) *
          (E j.succ y - partialDeriv j b y)) ^ 2) (f := fun _ => (0 : ℝ))
        (fun y => (2 * L) ^ 2 * (E j.succ y - partialDeriv j b y) ^ 2)
        (fun k => (hF2 k).aestronglyMeasurable.pow 2)
        ((hEj j).integrable_sq.const_mul _)
        (fun k => Eventually.of_forall fun y => by
          have h1 := hGL ((φ (ns k)).val y - b y)
          have h2 := hGL (E 0 y - b y)
          have h3 := abs_sub (deriv G ((φ (ns k)).val y - b y)) (deriv G (E 0 y - b y))
          have hx : |deriv G ((φ (ns k)).val y - b y) - deriv G (E 0 y - b y)| ≤ 2 * L := by
            linarith
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [sq_abs (deriv G ((φ (ns k)).val y - b y) - deriv G (E 0 y - b y)),
            abs_nonneg (deriv G ((φ (ns k)).val y - b y) - deriv G (E 0 y - b y))])
        (by
          filter_upwards [hae'] with y hy
          have h1 : Tendsto (fun k => deriv G ((φ (ns k)).val y - b y)) atTop
              (𝓝 (deriv G (E 0 y - b y))) := (hG'c.tendsto _).comp (hy.sub_const (b y))
          have h2 := ((h1.sub_const (deriv G (E 0 y - b y))).mul_const
            (E j.succ y - partialDeriv j b y)).pow 2
          simpa using h2)
      simpa using h
    have hn2 : Tendsto (fun k => ‖(hF2 k).toLp _‖) atTop (𝓝 0) := by
      have heq (k : ℕ) : ‖(hF2 k).toLp _‖ = Real.sqrt (∫ y in U,
          ((deriv G ((φ (ns k)).val y - b y) - deriv G (E 0 y - b y)) *
            (E j.succ y - partialDeriv j b y)) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg ((hF2 k).toLp _)), l2_norm_sq]
        congr 1
        apply integral_congr_ae
        filter_upwards [(hF2 k).coeFn_toLp] with y hy
        rw [hy]
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at h
      exact h.congr fun k => (heq k).symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k => L * ‖(test_partial_memLp (φ (ns k)) j).toLp
        (partialDeriv j (φ (ns k)).val) - E j.succ‖ + ‖(hF2 k).toLp _‖)
      (fun k => norm_nonneg _) (fun k => ?_) ?_
    · rw [hsplit k]
      exact (norm_add_le _ _).trans (add_le_add (hn1 k) le_rfl)
    · have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp
        ((hcj j).comp hns.tendsto_atTop)).const_mul L
      rw [mul_zero] at h1
      have h := h1.add hn2
      rw [add_zero] at h
      exact h

/-- **Truncation in the zero-trace closure.** For `E` in the zero-trace closure on a
triadic open cube, `b` smooth and nonnegative on the cube, and `G` smooth with
`|G'| ≤ L` and `G = 0` on `(-∞, 0]`, the graph `(G(E - b), G'(E - b) (∇E - ∇b))` lies
in the zero-trace closure. -/
theorem exists_truncation_mem_zeroTraceSubmodule {m : ℕ} {a : Point d}
    {E : H1Product (triadicOpenCube m a)} (hE : E ∈ zeroTraceSubmodule (triadicOpenCube m a))
    {b : Point d → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hb0 : ∀ x ∈ triadicOpenCube m a, 0 ≤ b x)
    {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : ∀ s, s ≤ 0 → G s = 0) {L : ℝ}
    (hGL : ∀ s, |deriv G s| ≤ L) :
    ∃ W ∈ zeroTraceSubmodule (triadicOpenCube m a),
      (W 0 : Point d → ℝ) =ᵐ[volume.restrict (triadicOpenCube m a)]
        (fun x => G (E 0 x - b x)) ∧
      ∀ i : Fin d, (W i.succ : Point d → ℝ) =ᵐ[volume.restrict (triadicOpenCube m a)]
        (fun x => deriv G (E 0 x - b x) * (E i.succ x - partialDeriv i b x)) := by
  haveI := isFiniteMeasure_triadicOpenCube m a
  exact truncation_aux (isOpen_triadicOpenCube m a)
    (fun K hK hKU => exists_cutoff_triadicOpenCube hK hKU)
    (fun f hf => memLp_two_of_continuous_triadicOpenCube hf m a) hE hb hb0 hG hG0 hGL

end
end PercolationClusterHomogenization.Continuum
