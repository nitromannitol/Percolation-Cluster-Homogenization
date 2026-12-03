import PercolationClusterHomogenization.Proofs.Continuum.AxisCubeGehringNormalization
import PercolationClusterHomogenization.Proofs.Continuum.CubeGehringGradientUpgrade
import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates

/-!
# Reverse Hölder normalization on coordinate cubes

The raw integral estimate for zero-extended fields implies the normalized
Gehring inequality uniformly over all centers and scales.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The squared magnitude of the coordinatewise zero extension. -/
theorem cubeSquaredMagnitude_eq_indicator_gradMagnitude_sq {d : ℕ} (m : ℕ)
    (corner : Point d) (g : Fin d → Point d → ℝ) :
    cubeSquaredMagnitude m corner g =
      fun x => gradMagnitude (fun i => (triadicOpenCube m corner).indicator (g i)) x ^ 2 := by
  classical
  funext x
  by_cases hx : x ∈ triadicOpenCube m corner
  · simp [cubeSquaredMagnitude, gradMagnitude, hx]
  · simp [cubeSquaredMagnitude, gradMagnitude, hx]

/-- The raw all-scale estimate gives the exact global Gehring inequality. -/
theorem exists_gehringRH_of_raw_axisCube_bound (d : ℕ) (hd : 2 ≤ d)
    (hraw : let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
      ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (m : ℕ) (corner z : Point d) (r : ℝ), 0 < r →
        ∀ (u : WeakW1 (triadicOpenCube m corner) 2) (F : Fin d → Point d → ℝ)
          (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m corner))),
          HasZeroTrace u → IsScalarForced 1 u F hF →
        let G := gradMagnitude (fun i => (triadicOpenCube m corner).indicator (u.grad i))
        let H := gradMagnitude (fun i => (triadicOpenCube m corner).indicator (F i))
        Integrable (fun x => G x ^ q) (volume.restrict (Metric.ball z (2 * r))) ∧
        Integrable (fun x => G x ^ 2) (volume.restrict (Metric.ball z r)) ∧
        Integrable (fun x => H x ^ 2) (volume.restrict (Metric.ball z (2 * r))) ∧
        (∫ x in Metric.ball z r, G x ^ 2) ≤
          C / r * (∫ x in Metric.ball z (2 * r), G x ^ q) ^ (2 / q) +
            D * ∫ x in Metric.ball z (2 * r), H x ^ 2) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      ∀ (m : ℕ) (corner : Point d) (u : WeakW1 (triadicOpenCube m corner) 2)
        (F : Fin d → Point d → ℝ)
        (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m corner))),
        HasZeroTrace u → IsScalarForced 1 u F hF →
        ∀ (z : PDE.Vec d) (r : ℝ), 0 < r →
          PDE.Gehring.GehringRH d 2 A B (cubeSquaredMagnitude m corner u.grad)
            (cubeSquaredMagnitude m corner F) z r := by
  dsimp only at hraw
  obtain ⟨C, D, hC, hD, hraw⟩ := hraw
  let k : ℝ := (2 : ℝ) ^ d / 4 ^ (d + 1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk0 : k ≠ 0 := ne_of_gt hk
  refine ⟨max 1 (C / k), D, le_max_left _ _, hD, ?_⟩
  intro m corner u F hF htrace hu z r hr
  let G := gradMagnitude (fun i => (triadicOpenCube m corner).indicator (u.grad i))
  let H := gradMagnitude (fun i => (triadicOpenCube m corner).indicator (F i))
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hq : 2 / q = ((d : ℝ) + 1) / d := by dsimp [q]; field_simp
  have hpow (x : Point d) : (G x ^ 2) ^ ((d : ℝ) / ((d : ℝ) + 1)) = G x ^ q := by
    have hG0 : 0 ≤ G x := Real.sqrt_nonneg _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hG0]
    congr 1
    dsimp [q]
    ring
  have hJ : 0 ≤ ∫ x in Metric.ball z (2 * r), G x ^ q :=
    integral_nonneg fun x => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hcoef : C ≤ max 1 (C / k) * k := by
    calc
      C = (C / k) * k := by field_simp
      _ ≤ max 1 (C / k) * k := mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le
  have hb := (hraw m corner z r hr u F hF htrace hu).2.2.2
  change (∫ x in Metric.ball z r, G x ^ 2) ≤ _ at hb
  rw [hq] at hb
  unfold PDE.Gehring.GehringRH
  rw [cubeSquaredMagnitude_eq_indicator_gradMagnitude_sq,
    cubeSquaredMagnitude_eq_indicator_gradMagnitude_sq]
  change (∫ x in PDE.centeredAxisCube z r, G x ^ 2) ≤ _
  have hnorm := PDE.volume_centeredAxisCube_mul_div_rpow (show 0 < d by omega) z hr hJ
  rw [PDE.centeredAxisCube_eq_metric_ball z hr,
    PDE.centeredAxisCube_eq_metric_ball z (by positivity : 0 < 2 * r)] at hnorm ⊢
  simp only [PDE.integralAverage, ← div_eq_inv_mul]
  change (∫ x in Metric.ball z r, G x ^ 2) ≤
    max 1 (C / k) * (volume (Metric.ball z r)).toReal *
      ((∫ x in Metric.ball z (2 * r), (G x ^ 2) ^ ((d : ℝ) / ((d : ℝ) + 1))) /
        (volume (Metric.ball z (2 * r))).toReal) ^ (((d : ℝ) + 1) / d) +
      D * ∫ x in Metric.ball z (2 * r), H x ^ 2
  simp_rw [hpow]
  change (volume (Metric.ball z r)).toReal *
      ((∫ x in Metric.ball z (2 * r), G x ^ q) /
        (volume (Metric.ball z (2 * r))).toReal) ^ (((d : ℝ) + 1) / d) =
    k / r * (∫ x in Metric.ball z (2 * r), G x ^ q) ^ (((d : ℝ) + 1) / d) at hnorm
  have hcoef' : C / r ≤ max 1 (C / k) * (k / r) := by
    exact (div_le_div_of_nonneg_right hcoef hr.le).trans_eq (by ring)
  have hp : 0 ≤ (∫ x in Metric.ball z (2 * r), G x ^ q) ^ (((d : ℝ) + 1) / d) :=
    Real.rpow_nonneg hJ _
  calc
    _ ≤ C / r * (∫ x in Metric.ball z (2 * r), G x ^ q) ^ (((d : ℝ) + 1) / d) +
        D * ∫ x in Metric.ball z (2 * r), H x ^ 2 := hb
    _ ≤ (max 1 (C / k) * (k / r)) *
        (∫ x in Metric.ball z (2 * r), G x ^ q) ^ (((d : ℝ) + 1) / d) +
        D * ∫ x in Metric.ball z (2 * r), H x ^ 2 := by
          gcongr
    _ = _ := by rw [mul_assoc, ← hnorm]; ring

end
end PercolationClusterHomogenization.Continuum
