import PercolationClusterHomogenization.Proofs.Continuum.CubeInteriorGehringBall
import PercolationClusterHomogenization.Proofs.Continuum.CubeBoundaryGehringBallAssembly
import PercolationClusterHomogenization.Proofs.Continuum.FiniteBallCoverAxisCube
import PercolationClusterHomogenization.Proofs.Continuum.AxisCubeBallBoundaryGeometry
import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceWeakDerivative
import PercolationClusterHomogenization.Proofs.Continuum.GradientMagnitudeLpConvergence
import PercolationClusterHomogenization.Proofs.Regularity.FiniteCoverEnergyAggregation

/-!
# Raw reverse Hölder bounds on coordinate balls

Finite Euclidean ball covers transfer interior and boundary energy estimates to centered
coordinate balls, retaining the integral of the forcing on the larger ball.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- A pair of interior and exterior ball estimates gives a coordinate-ball estimate.
The three integrands and their integrability are kept explicit so the result applies to the
zero-extended gradient and indicator forcing. -/
theorem integral_le_of_interior_boundary_ball_bounds {d : ℕ} (U : Set (Point d))
    (N : ℕ)
    (hcover : ∀ (z : Point d) (r : ℝ), 0 < r →
      ∃ centers : Finset (Point d), centers.card ≤ N ∧
        (∀ c ∈ centers, c ∈ Metric.closedBall z r) ∧
        (∀ x ∈ Metric.ball z r, ∃ c ∈ centers, x ∈ euclideanBall c (r / 16)) ∧
        (∀ c ∈ centers, euclideanBall c (r / 2) ⊆ Metric.ball z (2 * r)))
    (f g h : Point d → ℝ) (p K_in K_boundary : ℝ)
    (hp : 0 ≤ p) (hKi : 0 ≤ K_in) (hKb : 0 ≤ K_boundary)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hfi : ∀ z R, 0 < R → IntegrableOn f (Metric.ball z R) volume)
    (hgi : ∀ z R, 0 < R → IntegrableOn g (Metric.ball z R) volume)
    (hhi : ∀ z R, 0 < R → IntegrableOn h (Metric.ball z R) volume)
    (hin : ∀ z R, 0 < R → euclideanBall z R ⊆ U →
      (∫ x in euclideanBall z (R / 2), g x) ≤
        K_in / R * (∫ x in euclideanBall z R, f x) ^ p +
          4 * ∫ x in euclideanBall z R, h x)
    (hboundary : ∀ z, z ∉ U → ∀ R, 0 < R →
      (∫ x in euclideanBall z (R / 2), g x) ≤
        K_boundary / R * (∫ x in euclideanBall z R, f x) ^ p +
          4 * ∫ x in euclideanBall z R, h x) :
    ∀ z r, 0 < r →
      (∫ x in Metric.ball z r, g x) ≤
        (8 * N * max K_in K_boundary) / r *
          (∫ x in Metric.ball z (2 * r), f x) ^ p +
        (4 * N) * ∫ x in Metric.ball z (2 * r), h x := by
  classical
  intro z r hr
  obtain ⟨centers, hcard, hcenters, hcover', houter⟩ := hcover z r hr
  let B : Set (Point d) := Metric.ball z (2 * r)
  let I : ℝ := ∫ x in B, f x
  let H : ℝ := ∫ x in B, h x
  let K : ℝ := max K_in K_boundary
  have hK : 0 ≤ K := le_trans hKi (le_max_left _ _)
  have hI : 0 ≤ I := integral_nonneg hf0
  have hH : 0 ≤ H := integral_nonneg hh0
  have hpow : 0 ≤ I ^ p := Real.rpow_nonneg hI _
  have hfB : IntegrableOn f B volume := hfi z (2 * r) (by positivity)
  have hgB : IntegrableOn g B volume := hgi z (2 * r) (by positivity)
  have hhB : IntegrableOn h B volume := hhi z (2 * r) (by positivity)
  have hle (c : Point d) (hc : c ∈ centers) :
      (∫ x in euclideanBall c (r / 16), g x) ≤ (8 * K / r) * I ^ p + 4 * H := by
    rcases euclideanBall_subset_or_exists_not_mem hr (hcenters c hc) U with hi | hb
    · have hs : euclideanBall c (r / 8) ⊆ B := by
        exact (Set.preimage_mono (Metric.ball_subset_ball (by linarith))).trans hi.2
      have hs' : euclideanBall c (r / 16) ⊆ euclideanBall c ((r / 8) / 2) := by
        apply Set.preimage_mono (Metric.ball_subset_ball ?_)
        linarith
      have hg' : IntegrableOn g (euclideanBall c ((r / 8) / 2)) volume :=
        hgB.mono_set ((Set.preimage_mono (Metric.ball_subset_ball (by linarith))).trans hi.2)
      have hf' : (∫ x in euclideanBall c (r / 8), f x) ≤ I :=
        setIntegral_mono_set hfB (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hs)
      have hh' : (∫ x in euclideanBall c (r / 8), h x) ≤ H :=
        setIntegral_mono_set hhB (Filter.Eventually.of_forall hh0) (Filter.Eventually.of_forall hs)
      have hfnon : 0 ≤ ∫ x in euclideanBall c (r / 8), f x := integral_nonneg hf0
      have hbnd := hin c (r / 8) (by positivity) hi.1
      have hgsub : (∫ x in euclideanBall c (r / 16), g x) ≤
          ∫ x in euclideanBall c ((r / 8) / 2), g x :=
        setIntegral_mono_set hg' (Filter.Eventually.of_forall hg0)
          (Filter.Eventually.of_forall hs')
      have hfp := Real.rpow_le_rpow hfnon hf' hp
      have hcK : K_in / (r / 8) ≤ 8 * K / r := by
        have hm := mul_nonneg (sub_nonneg.mpr (le_max_left K_in K_boundary)) hr.le
        apply (div_le_div_iff₀ (by positivity : 0 < r / 8) hr).2
        dsimp [K] at hm ⊢
        nlinarith
      have hcoef : 0 ≤ K_in / (r / 8) := div_nonneg hKi (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hfp hcoef,
        mul_le_mul_of_nonneg_right hcK hpow]
    · obtain ⟨y, hy, _, hsmall, hlarge⟩ := hb
      have hg' : IntegrableOn g (euclideanBall y ((r / 2) / 2)) volume :=
        hgB.mono_set ((Set.preimage_mono (Metric.ball_subset_ball (by linarith))).trans hlarge)
      have hsmall' : euclideanBall c (r / 16) ⊆ euclideanBall y ((r / 2) / 2) := by
        simpa only [show r / 2 / 2 = r / 4 by ring] using hsmall
      have hf' : (∫ x in euclideanBall y (r / 2), f x) ≤ I :=
        setIntegral_mono_set hfB (Filter.Eventually.of_forall hf0)
          (Filter.Eventually.of_forall hlarge)
      have hh' : (∫ x in euclideanBall y (r / 2), h x) ≤ H :=
        setIntegral_mono_set hhB (Filter.Eventually.of_forall hh0)
          (Filter.Eventually.of_forall hlarge)
      have hfnon : 0 ≤ ∫ x in euclideanBall y (r / 2), f x := integral_nonneg hf0
      have hbnd := hboundary y hy (r / 2) (by positivity)
      have hgsub : (∫ x in euclideanBall c (r / 16), g x) ≤
          ∫ x in euclideanBall y ((r / 2) / 2), g x :=
        setIntegral_mono_set hg' (Filter.Eventually.of_forall hg0)
          (Filter.Eventually.of_forall hsmall')
      have hfp := Real.rpow_le_rpow hfnon hf' hp
      have hcK : K_boundary / (r / 2) ≤ 8 * K / r := by
        have hm := mul_nonneg (sub_nonneg.mpr (le_max_right K_in K_boundary)) hr.le
        have hm' := mul_nonneg hK hr.le
        apply (div_le_div_iff₀ (by positivity : 0 < r / 2) hr).2
        dsimp [K] at hm' ⊢
        nlinarith
      have hcoef : 0 ≤ K_boundary / (r / 2) := div_nonneg hKb (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hfp hcoef,
        mul_le_mul_of_nonneg_right hcK hpow]
  have hs : Metric.ball z r ⊆ ⋃ c ∈ centers, euclideanBall c (r / 16) := by
    intro x hx
    obtain ⟨c, hc, hx⟩ := hcover' x hx
    exact mem_iUnion₂.mpr ⟨c, hc, hx⟩
  have hm (c : Point d) : MeasurableSet (euclideanBall c (r / 16)) :=
    (Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 _)).measurableSet
  have hloc (c : Point d) (hc : c ∈ centers) :
      IntegrableOn g (euclideanBall c (r / 16)) volume :=
    hgB.mono_set ((Set.preimage_mono (Metric.ball_subset_ball (by linarith))).trans (houter c hc))
  have hM : 0 ≤ (8 * K / r) * I ^ p + 4 * H := by positivity
  have hbound := Rigidity.Proofs.Regularity.setIntegral_le_card_mul_of_finite_cover
    volume centers (Metric.ball z r) (fun c => euclideanBall c (r / 16)) g N
    ((8 * K / r) * I ^ p + 4 * H) Metric.isOpen_ball.measurableSet
    (fun c _ => hm c) hs hloc (Filter.Eventually.of_forall hg0) hM hcard hle
  calc
    _ ≤ (N : ℝ) * ((8 * K / r) * I ^ p + 4 * H) := hbound
    _ = _ := by dsimp [K, I, H, B]; ring

/-- The raw coordinate-ball estimate follows from the interior and boundary ball estimates.
The hypotheses are the two ball-estimate interfaces, including their integrability conclusions. -/
theorem exists_axisCube_raw_reverse_holder_of_ball_bounds (d : ℕ) (hd : 2 ≤ d)
    (hin : let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (a z : Point d) (r : ℝ), 0 < r →
        euclideanBall z r ⊆ triadicOpenCube k a →
        ∀ (u : WeakW1 (triadicOpenCube k a) 2) (F : Fin d → Point d → ℝ)
          (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube k a)))
          (htrace : HasZeroTrace u), IsScalarForced 1 u F hF →
        let hU := (isOpen_triadicOpenCube k a).measurableSet
        let v := u.zeroExtension hU htrace
        Integrable (fun x => (gradMagnitude v.grad x) ^ q) (volume.restrict (euclideanBall z r)) ∧
        Integrable (fun x => (gradMagnitude v.grad x) ^ 2)
          (volume.restrict (euclideanBall z (r / 2))) ∧
        Integrable (fun x => (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2)
          (volume.restrict (euclideanBall z r)) ∧
        (∫ x in euclideanBall z (r / 2), (gradMagnitude v.grad x) ^ 2) ≤
          K / r * (∫ x in euclideanBall z r, (gradMagnitude v.grad x) ^ q) ^ (2 / q) +
            4 * ∫ x in euclideanBall z r,
              (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2)
    (hboundary : let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (a z : Point d), z ∉ triadicOpenCube k a →
        ∀ (r : ℝ), 0 < r →
        ∀ (u : WeakW1 (triadicOpenCube k a) 2) (F : Fin d → Point d → ℝ)
          (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube k a)))
          (htrace : HasZeroTrace u), IsScalarForced 1 u F hF →
        let hU := (isOpen_triadicOpenCube k a).measurableSet
        let v := u.zeroExtension hU htrace
        Integrable (fun x => (gradMagnitude v.grad x) ^ q) (volume.restrict (euclideanBall z r)) ∧
        Integrable (fun x => (gradMagnitude v.grad x) ^ 2)
          (volume.restrict (euclideanBall z (r / 2))) ∧
        Integrable (fun x => (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2)
          (volume.restrict (euclideanBall z r)) ∧
        (∫ x in euclideanBall z (r / 2), (gradMagnitude v.grad x) ^ 2) ≤
          K / r * (∫ x in euclideanBall z r, (gradMagnitude v.grad x) ^ q) ^ (2 / q) +
            4 * ∫ x in euclideanBall z r,
              (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (k : ℕ) (a z : Point d) (r : ℝ), 0 < r →
      ∀ (u : WeakW1 (triadicOpenCube k a) 2) (F : Fin d → Point d → ℝ)
        (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube k a)))
        (htrace : HasZeroTrace u), IsScalarForced 1 u F hF →
      let hU := (isOpen_triadicOpenCube k a).measurableSet
      let v := u.zeroExtension hU htrace
      Integrable (fun x => (gradMagnitude v.grad x) ^ q) (volume.restrict (Metric.ball z (2 * r))) ∧
      Integrable (fun x => (gradMagnitude v.grad x) ^ 2) (volume.restrict (Metric.ball z r)) ∧
      Integrable (fun x => (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2)
        (volume.restrict (Metric.ball z (2 * r))) ∧
      (∫ x in Metric.ball z r, (gradMagnitude v.grad x) ^ 2) ≤
        C / r * (∫ x in Metric.ball z (2 * r), (gradMagnitude v.grad x) ^ q) ^ (2 / q) +
        D * ∫ x in Metric.ball z (2 * r),
          (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2 := by
  classical
  dsimp only at hin hboundary ⊢
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq2 : q ≤ 2 := by dsimp [q]; apply (div_le_iff₀ (by positivity)).2; linarith
  obtain ⟨Ki, hKi, hi⟩ := hin
  obtain ⟨Kb, hKb, hb⟩ := hboundary
  obtain ⟨N, hcover⟩ := exists_finite_euclideanBall_cover d
  have hK : 0 ≤ max Ki Kb := le_trans hKi (le_max_left _ _)
  refine ⟨8 * N * max Ki Kb, 4 * N, by positivity, by positivity, ?_⟩
  intro k a z r hr u F hF htrace hu
  let U := triadicOpenCube k a
  let hU : MeasurableSet U := (isOpen_triadicOpenCube k a).measurableSet
  let v := u.zeroExtension hU htrace
  let G := gradMagnitude v.grad
  let H := gradMagnitude (fun i => U.indicator (F i))
  have hG0 : ∀ x, 0 ≤ G x := fun _ => Real.sqrt_nonneg _
  have hG : MemLp G 2 (volume : Measure (Point d)) := by
    apply memLp_gradMagnitude
    intro i
    simpa only [Measure.restrict_univ] using v.grad_memLp i
  have hH : MemLp H 2 (volume : Measure (Point d)) := by
    apply memLp_gradMagnitude
    intro i
    exact (memLp_indicator_iff_restrict hU).2 (hF i)
  have hg : ∀ z R, 0 < R → IntegrableOn (fun x => G x ^ 2) (Metric.ball z R) volume := by
    intro z R _
    exact hG.integrable_sq.mono_measure Measure.restrict_le_self
  have hh : ∀ z R, 0 < R → IntegrableOn (fun x => H x ^ 2) (Metric.ball z R) volume := by
    intro z R _
    exact hH.integrable_sq.mono_measure Measure.restrict_le_self
  have hf : ∀ z R, 0 < R → IntegrableOn (fun x => G x ^ q) (Metric.ball z R) volume := by
    intro z R _
    let μ := volume.restrict (Metric.ball z R)
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hGq : MemLp G (ENNReal.ofReal q) μ :=
      (hG.mono_measure Measure.restrict_le_self).mono_exponent (by
        simpa using ENNReal.ofReal_le_ofReal hq2)
    change Integrable (fun x => G x ^ q) μ
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, abs_of_nonneg (hG0 _)] using
      hGq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  refine ⟨hf z (2 * r) (by positivity), hg z r hr, hh z (2 * r) (by positivity), ?_⟩
  have h := integral_le_of_interior_boundary_ball_bounds U N hcover
    (fun x => G x ^ q) (fun x => G x ^ 2) (fun x => H x ^ 2)
    (2 / q) Ki Kb (by positivity) hKi hKb
    (fun x => Real.rpow_nonneg (hG0 x) _) (fun x => sq_nonneg _) (fun x => sq_nonneg _)
    hf hg hh
    (fun c R hR hs => (hi k a c R hR hs u F hF htrace hu).2.2.2)
    (fun c hc R hR => (hb k a c hc R hR u F hF htrace hu).2.2.2)
    z r hr
  exact h

/-- The zero-extended gradient satisfies the raw reverse Hölder estimate at every scale. -/
theorem exists_axisCube_raw_reverse_holder (d : ℕ) (hd : 2 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (k : ℕ) (a z : Point d) (r : ℝ), 0 < r →
      ∀ (u : WeakW1 (triadicOpenCube k a) 2) (F : Fin d → Point d → ℝ)
        (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube k a)))
        (htrace : HasZeroTrace u), IsScalarForced 1 u F hF →
      let hU := (isOpen_triadicOpenCube k a).measurableSet
      let v := u.zeroExtension hU htrace
      Integrable (fun x => (gradMagnitude v.grad x) ^ q) (volume.restrict (Metric.ball z (2 * r))) ∧
      Integrable (fun x => (gradMagnitude v.grad x) ^ 2) (volume.restrict (Metric.ball z r)) ∧
      Integrable (fun x => (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2)
        (volume.restrict (Metric.ball z (2 * r))) ∧
      (∫ x in Metric.ball z r, (gradMagnitude v.grad x) ^ 2) ≤
        C / r * (∫ x in Metric.ball z (2 * r), (gradMagnitude v.grad x) ^ q) ^ (2 / q) +
        D * ∫ x in Metric.ball z (2 * r),
          (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2 := by
  exact exists_axisCube_raw_reverse_holder_of_ball_bounds d hd
    (exists_cube_interior_energy_gehring d hd) (exists_cube_boundary_energy_gehring d hd)

end
end PercolationClusterHomogenization.Continuum
