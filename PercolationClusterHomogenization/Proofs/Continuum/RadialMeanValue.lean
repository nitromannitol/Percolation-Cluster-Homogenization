import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A mean value property for radial kernels

Let `G` be smooth on `ℝ` and vanish on `[r², ∞)`, and let `H` be smooth with vanishing
Laplacian on the open Euclidean ball of radius `r` about `x`. Then
`∫ H (x - z) G'(|z|²) dz = H x ∫ G'(|z|²) dz`.

The function `s ↦ ∫ H (x - s z) G'(|z|²) dz` is differentiated under the integral. Since
`2 zᵢ G'(|z|²)` is the `i`-th derivative of `G(|z|²)`, integration by parts turns the
derivative at `s` into `-(s/2) ∫ ΔH (x - s z) G(|z|²) dz`, which vanishes for `0 ≤ s ≤ 1`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The squared Euclidean norm in coordinates. -/
def coordSqNorm (z : Point d) : ℝ := ∑ i, z i ^ 2

theorem coordSqNorm_nonneg (z : Point d) : 0 ≤ coordSqNorm z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i)

theorem coordSqNorm_smul (s : ℝ) (z : Point d) :
    coordSqNorm (s • z) = s ^ 2 * coordSqNorm z := by
  unfold coordSqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem contDiff_coordSqNorm : ContDiff ℝ (⊤ : ℕ∞) (coordSqNorm (d := d)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

theorem continuous_coordSqNorm : Continuous (coordSqNorm (d := d)) :=
  contDiff_coordSqNorm.continuous

theorem partialDeriv_coordSqNorm (i : Fin d) (z : Point d) :
    partialDeriv i coordSqNorm z = 2 * z i := by
  have h : HasFDerivAt (coordSqNorm (d := d))
      (∑ j : Fin d, ((2 : ℕ) • z j ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) z :=
    HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j z).pow 2
  change fderiv ℝ coordSqNorm z (Pi.single i 1) = _
  rw [h.fderiv]
  simp [Pi.single_apply]

/-- The chain rule for a function of the squared Euclidean norm. -/
theorem partialDeriv_comp_coordSqNorm {G : ℝ → ℝ} (hG : Differentiable ℝ G) (i : Fin d)
    (z : Point d) :
    partialDeriv i (fun y => G (coordSqNorm y)) z = deriv G (coordSqNorm z) * (2 * z i) := by
  have hc : HasFDerivAt (coordSqNorm (d := d)) (fderiv ℝ coordSqNorm z) z :=
    ((contDiff_coordSqNorm.differentiable (by simp)) z).hasFDerivAt
  have h := (hG (coordSqNorm z)).hasDerivAt.comp_hasFDerivAt z hc
  show fderiv ℝ (G ∘ coordSqNorm) z (Pi.single i 1) = _
  rw [h.fderiv]
  change deriv G (coordSqNorm z) * partialDeriv i coordSqNorm z = _
  rw [partialDeriv_coordSqNorm]

/-- A derivative applied to a vector is the sum of the coordinate derivatives. -/
theorem fderiv_apply_eq_sum_partialDeriv (H : Point d → ℝ) (y z : Point d) :
    fderiv ℝ H y z = ∑ i, z i * partialDeriv i H y := by
  have hz : z = ∑ i, z i • (Pi.single i (1 : ℝ) : Point d) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem isCompact_coordSqNorm_le (r : ℝ) :
    IsCompact {z : Point d | coordSqNorm z ≤ r ^ 2} := by
  apply (isCompact_closedBall (0 : Point d) |r|).of_isClosed_subset
    (isClosed_le continuous_coordSqNorm continuous_const)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
  intro i
  rw [Real.norm_eq_abs]
  have hi : z i ^ 2 ≤ r ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
      (Finset.mem_univ i)) hz
  exact sq_le_sq.mp hi

private theorem hasCompactSupport_of_eq_zero_outside {f : Point d → ℝ} {K : Set (Point d)}
    (hK : IsCompact K) (hf : ∀ z, z ∉ K → f z = 0) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hK (isClosed_tsupport f)
    (closure_minimal (fun z hz => by_contra fun h => hz (hf z h)) hK.isClosed)

private theorem deriv_eq_zero_of_sq_lt {G : ℝ → ℝ} {r : ℝ} (hGr : ∀ τ, r ^ 2 ≤ τ → G τ = 0)
    {τ : ℝ} (hτ : r ^ 2 < τ) : deriv G τ = 0 := by
  have h : G =ᶠ[𝓝 τ] fun _ => 0 :=
    (eventually_gt_nhds hτ).mono fun t ht => hGr t ht.le
  rw [h.deriv_eq]
  simp

/-- Differentiation in the dilation parameter under the integral sign. -/
theorem hasDerivAt_integral_comp_smul {H : Point d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {k : Point d → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k) (x : Point d)
    (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ z, H (x - s • z) * k z)
      (∫ z, -(fderiv ℝ H (x - s₀ • z) z) * k z) s₀ := by
  have hHd : Differentiable ℝ H := hH.differentiable (by simp)
  have hDHc : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by simp)
  have hcontF' : Continuous (fun p : ℝ × Point d => -(fderiv ℝ H (x - p.1 • p.2) p.2) * k p.2) := by
    have h1 : Continuous (fun p : ℝ × Point d => x - p.1 • p.2) :=
      continuous_const.sub (continuous_fst.smul continuous_snd)
    exact ((hDHc.comp h1).clm_apply continuous_snd).neg.mul (hkc.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ 1).prod hks).exists_bound_of_continuousOn
    hcontF'.continuousOn
  have hl (s : ℝ) : Continuous (fun z : Point d => x - s • z) :=
    continuous_const.sub (continuous_id.const_smul s)
  have hFc (s : ℝ) : Continuous (fun z : Point d => H (x - s • z) * k z) :=
    (hH.continuous.comp (hl s)).mul hkc
  have hF'c : Continuous (fun z : Point d => -(fderiv ℝ H (x - s₀ • z) z) * k z) :=
    ((hDHc.comp (hl s₀)).clm_apply continuous_id).neg.mul hkc
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s z => H (x - s • z) * k z)
    (F' := fun s z => -(fderiv ℝ H (x - s • z) z) * k z) (x₀ := s₀)
    (bound := (tsupport k).indicator fun _ => C) (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hFc s).aestronglyMeasurable)
    ((hFc s₀).integrable_of_hasCompactSupport hks.mul_left)
    hF'c.aestronglyMeasurable
    (Eventually.of_forall fun z s hs => by
      by_cases hz : z ∈ tsupport k
      · rw [Set.indicator_of_mem hz]
        exact hC (s, z) ⟨Metric.ball_subset_closedBall hs, hz⟩
      · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, mul_zero,
          norm_zero])
    ((continuousOn_const.integrableOn_compact hks).integrable_indicator
      (isClosed_tsupport k).measurableSet)
    (Eventually.of_forall fun z s _ => by
      have hl : HasDerivAt (fun t : ℝ => x - t • z) (-z) s := by
        simpa using ((hasDerivAt_id s).smul_const z).const_sub x
      have h := ((hHd (x - s • z)).hasFDerivAt.comp_hasDerivAt s hl).mul_const (k z)
      exact h.congr_deriv (by rw [map_neg]))
  exact key.2

/-- Integration by parts moving a coordinate derivative onto a dilated function. -/
theorem integral_partialDeriv_comp_mul_partialDeriv {H Ψ : Point d → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΨs : HasCompactSupport Ψ)
    (x : Point d) (s : ℝ) (i : Fin d) :
    (∫ z, partialDeriv i H (x - s • z) * partialDeriv i Ψ z) =
      s * ∫ z, partialDeriv i (partialDeriv i H) (x - s • z) * Ψ z := by
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i H) :=
    (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hfs : ContDiff ℝ (⊤ : ℕ∞) (fun z : Point d => partialDeriv i H (x - s • z)) :=
    hPi.comp (contDiff_const.sub (contDiff_id.const_smul s))
  have hpd (z : Point d) :
      fderiv ℝ (fun z : Point d => partialDeriv i H (x - s • z)) z (Pi.single i 1) =
        -(s * partialDeriv i (partialDeriv i H) (x - s • z)) := by
    have hin : HasFDerivAt (fun z : Point d => x - s • z)
        (-(s • ContinuousLinearMap.id ℝ (Point d))) z :=
      ((hasFDerivAt_id z).const_smul s).const_sub x
    have hc := ((hPi.differentiable (by simp)) (x - s • z)).hasFDerivAt.comp z hin
    rw [show (fun z : Point d => partialDeriv i H (x - s • z)) =
      (partialDeriv i H) ∘ (fun z : Point d => x - s • z) from rfl, hc.fderiv]
    change fderiv ℝ (partialDeriv i H) (x - s • z) (-(s • (Pi.single i 1 : Point d))) = _
    rw [map_neg, map_smul, smul_eq_mul]
    rfl
  have hdfc : Continuous (fun z : Point d =>
      fderiv ℝ (fun z : Point d => partialDeriv i H (x - s • z)) z (Pi.single i 1)) :=
    (hfs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdΨc : Continuous (fun z : Point d => fderiv ℝ Ψ z (Pi.single i 1)) :=
    (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun z : Point d => partialDeriv i H (x - s • z)) (g := Ψ) (v := Pi.single i 1)
    ((hdfc.mul hΨ.continuous).integrable_of_hasCompactSupport hΨs.mul_left)
    ((hfs.continuous.mul hdΨc).integrable_of_hasCompactSupport
      ((hΨs.fderiv_apply ℝ (Pi.single i 1)).mul_left))
    ((hfs.continuous.mul hΨ.continuous).integrable_of_hasCompactSupport hΨs.mul_left)
    (fun z _ => hfs.differentiable (by simp) z)
    (fun z _ => hΨ.differentiable (by simp) z)
  simp_rw [hpd] at h
  simp only [neg_mul, integral_neg, neg_neg, mul_assoc, integral_const_mul] at h
  exact h

/-- **Mean value property for radial kernels.** -/
theorem integral_mul_deriv_coordSqNorm {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {r : ℝ}
    (hGr : ∀ τ, r ^ 2 ≤ τ → G τ = 0) {H : Point d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (x : Point d)
    (hΔ : ∀ y, coordSqNorm (y - x) < r ^ 2 → ∑ i, partialDeriv i (partialDeriv i H) y = 0) :
    (∫ z, H (x - z) * deriv G (coordSqNorm z)) =
      H x * ∫ z : Point d, deriv G (coordSqNorm z) := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hK := isCompact_coordSqNorm_le (d := d) r
  have hkc : Continuous (fun z : Point d => deriv G (coordSqNorm z)) :=
    (hG.continuous_deriv (by simp)).comp continuous_coordSqNorm
  have hks : HasCompactSupport (fun z : Point d => deriv G (coordSqNorm z)) :=
    hasCompactSupport_of_eq_zero_outside hK fun z hz =>
      deriv_eq_zero_of_sq_lt hGr (lt_of_not_ge hz)
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Point d => G (coordSqNorm z)) :=
    hG.comp contDiff_coordSqNorm
  have hΨs : HasCompactSupport (fun z : Point d => G (coordSqNorm z)) :=
    hasCompactSupport_of_eq_zero_outside hK fun z hz => hGr _ (lt_of_not_ge hz).le
  have hPi (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i H) :=
    (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hPPi (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i (partialDeriv i H)) :=
    ((hPi i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdΨc (i : Fin d) : Continuous (partialDeriv i (fun z : Point d => G (coordSqNorm z))) :=
    ((hΨ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hdΨs (i : Fin d) :
      HasCompactSupport (partialDeriv i (fun z : Point d => G (coordSqNorm z))) :=
    hΨs.fderiv_apply ℝ (Pi.single i 1)
  have hline (s : ℝ) : Continuous (fun z : Point d => x - s • z) :=
    continuous_const.sub (continuous_id.const_smul s)
  have hderiv (s : ℝ) := hasDerivAt_integral_comp_smul hH hkc hks x s
  have hzero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (∫ z, -(fderiv ℝ H (x - s • z) z) * deriv G (coordSqNorm z)) = 0 := by
    have hpt (z : Point d) : -(fderiv ℝ H (x - s • z) z) * deriv G (coordSqNorm z) =
        ∑ i, (-1 / 2 : ℝ) * (partialDeriv i H (x - s • z) *
          partialDeriv i (fun y : Point d => G (coordSqNorm y)) z) := by
      rw [fderiv_apply_eq_sum_partialDeriv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_comp_coordSqNorm hGd]
      ring
    have hint (i : Fin d) : Integrable (fun z : Point d => (-1 / 2 : ℝ) *
        (partialDeriv i H (x - s • z) *
          partialDeriv i (fun y : Point d => G (coordSqNorm y)) z)) :=
      ((((hPi i).continuous.comp (hline s)).mul (hdΨc i)).integrable_of_hasCompactSupport
        (hdΨs i).mul_left).const_mul _
    have hint2 (i : Fin d) : Integrable (fun z : Point d =>
        partialDeriv i (partialDeriv i H) (x - s • z) * G (coordSqNorm z)) :=
      (((hPPi i).continuous.comp (hline s)).mul hΨ.continuous).integrable_of_hasCompactSupport
        hΨs.mul_left
    have hpt0 (z : Point d) :
        (∑ i, partialDeriv i (partialDeriv i H) (x - s • z)) * G (coordSqNorm z) = 0 := by
      by_cases hz : coordSqNorm z < r ^ 2
      · rw [hΔ _ ?_, zero_mul]
        rw [sub_sub_cancel_left, ← neg_smul, coordSqNorm_smul]
        have hs2 : (-s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        calc (-s) ^ 2 * coordSqNorm z ≤ 1 * coordSqNorm z :=
              mul_le_mul_of_nonneg_right hs2 (coordSqNorm_nonneg z)
          _ < r ^ 2 := by linarith
      · rw [hGr _ (not_lt.mp hz), mul_zero]
    have hsum : (∫ z, (∑ i, partialDeriv i (partialDeriv i H) (x - s • z)) *
        G (coordSqNorm z)) = ∑ i, ∫ z, partialDeriv i (partialDeriv i H) (x - s • z) *
          G (coordSqNorm z) := by
      rw [← integral_finsetSum _ (fun i _ => hint2 i)]
      congr 1
      funext z
      rw [Finset.sum_mul]
    have hvanish : (∫ z, (∑ i, partialDeriv i (partialDeriv i H) (x - s • z)) *
        G (coordSqNorm z)) = 0 := by
      rw [show (fun z : Point d => (∑ i, partialDeriv i (partialDeriv i H) (x - s • z)) *
          G (coordSqNorm z)) = fun _ => 0 from funext hpt0, integral_zero]
    calc (∫ z, -(fderiv ℝ H (x - s • z) z) * deriv G (coordSqNorm z))
        = ∫ z, ∑ i, (-1 / 2 : ℝ) * (partialDeriv i H (x - s • z) *
            partialDeriv i (fun y : Point d => G (coordSqNorm y)) z) := by
          congr 1
          funext z
          exact hpt z
      _ = ∑ i, ∫ z, (-1 / 2 : ℝ) * (partialDeriv i H (x - s • z) *
            partialDeriv i (fun y : Point d => G (coordSqNorm y)) z) :=
          integral_finsetSum _ (fun i _ => hint i)
      _ = ∑ i, (-1 / 2 : ℝ) * (s * ∫ z, partialDeriv i (partialDeriv i H) (x - s • z) *
            G (coordSqNorm z)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul,
            integral_partialDeriv_comp_mul_partialDeriv hH hΨ hΨs x s i]
      _ = (-1 / 2 * s) * ∫ z, (∑ i, partialDeriv i (partialDeriv i H) (x - s • z)) *
            G (coordSqNorm z) := by
          rw [hsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = 0 := by rw [hvanish, mul_zero]
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s => ∫ z, H (x - s • z) * deriv G (coordSqNorm z)) (a := 0) (b := 1)
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s hs => by
      have h := (hderiv s).hasDerivWithinAt (s := Ici s)
      rwa [hzero s (Ico_subset_Icc_self hs)] at h)
    1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, zero_smul, sub_zero] at hconst
  rw [hconst, integral_const_mul]

end
end PercolationClusterHomogenization.Continuum
