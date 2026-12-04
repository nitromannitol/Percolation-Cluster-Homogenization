import PercolationClusterHomogenization.Proofs.Continuum.MollifiedHomogenizedCommonScale
import PercolationClusterHomogenization.Proofs.Continuum.TriadicInteriorHessian
import PercolationClusterHomogenization.Proofs.Continuum.TriadicAverage

/-!
# Physical averages for homogenized Dirichlet solutions

The gradient and interior Hessian estimates use the Lebesgue volumes of their
respective cubes.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open PercolationClusterHomogenization.Continuum
open scoped ENNReal

namespace Rigidity.Continuum

/-- The mollified Dirichlet solution satisfies the gradient and interior Hessian
estimates in physical cube averages above the common geometric–Meyers scale. -/
theorem exists_mollifiedHomogenized_averages_geometricMeyers_scale
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p) :
    ∃ r : ℝ, 2 < r ∧ r < (p + 2) / 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (prob : unitInterval), criticalProbability d < (prob : ℝ) → ∀ (ρ : CellKernel d),
    ∃ ε CM K s θ : ℝ, 0 < ε ∧ 0 ≤ CM ∧ 1 ≤ K ∧ 0 < s ∧ 0 < θ ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ IsOsBond d prob M s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d prob, ∃ hP : PartitionEvent ω,
          (∀ x : Vertex d, ∃! Q : TriadicCube d,
            x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε CM ω)) ∧
          ∀ m : ℕ, M ω ≤ (3 : ℝ) ^ m →
            ∃ hU : PartitionResolved ω (originCube d m),
            ∀ u : Vertex d → ℝ,
              let corner : Point d := fun _ => -(((3 : ℝ) ^ m - 1) / 2)
              let f := mollifiedCubeDatumGraph (by omega : 0 < d) hP m hU u ρ
                (ENNReal.ofReal ((p + 2) / 2))
              ∀ v : WeakW1 (triadicOpenCube m corner) 2,
                SameTrace v (weakW1_mono_exponent f (by
                  simpa using ENNReal.ofReal_le_ofReal
                    (show (2 : ℝ) ≤ (p + 2) / 2 by linarith))) →
                IsHomogenizedHarmonic prob v →
                ∀ l : ℕ, 1 ≤ l → l < m →
                (∃ w : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal r),
                  w.value = v.value ∧ w.grad = v.grad) ∧
                volumeAveragePower (triadicOpenCube m corner) r (gradMagnitude v.grad) ≤
                  C * ENNReal.ofReal (K * cubeGradNorm ω m p u) ∧
                let innerCorner : Point d := fun _ => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2)
                let side : ℝ := (3 : ℝ) ^ m - (3 : ℝ) ^ l
                ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
                  w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
                  (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
                  ENNReal.ofReal ((3 : ℝ) ^ l) *
                    volumeAveragePower (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤
                  C * ENNReal.ofReal (K * cubeGradNorm ω m p u) := by
  obtain ⟨r, hr, hrt, C, hC, hregularity⟩ :=
    exists_mollifiedHomogenized_regularity_geometricMeyers_scale hd hp
  refine ⟨r, hr, hrt, (2 : ℝ≥0∞) ^ d * 3 * C, by finiteness, ?_⟩
  intro prob hpc ρ
  obtain ⟨ε, CM, K, s, θ, hε, hCM, hK, hs, hθ, M, hMm, hM0, hMos, hM⟩ :=
    hregularity prob hpc ρ
  refine ⟨ε, CM, K, s, θ, hε, hCM, hK, hs, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hM] with ω hω
  obtain ⟨hP, hQ, hscales⟩ := hω
  refine ⟨hP, hQ, fun m hm => ?_⟩
  obtain ⟨hU, hbound⟩ := hscales m hm
  refine ⟨hU, fun u v htrace hv l hl hlm => ?_⟩
  obtain ⟨hw, hg, hh⟩ := hbound u v htrace hv
  have hmpos : 0 < m := by omega
  let corner : Point d := fun _ => -(((3 : ℝ) ^ m - 1) / 2)
  have havg := volumeAveragePower_le_normalizedPower (triadicOpenCube m corner)
    (by linarith : 1 ≤ r) (gradMagnitude v.grad)
    (normalization_mul_two_inv_pow_le_volume_triadicOpenCube hmpos corner)
  refine ⟨hw, ?_, ?_⟩
  · calc
      _ ≤ (2 : ℝ≥0∞) ^ d * normalizedPower m _ r (gradMagnitude v.grad) := havg
      _ ≤ (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal (K * cubeGradNorm ω m p u)) :=
        mul_le_mul_right hg _
      _ ≤ (2 : ℝ≥0∞) ^ d * 3 * C * ENNReal.ofReal (K * cubeGradNorm ω m p u) := by
        calc
          _ = (2 : ℝ≥0∞) ^ d * 1 * (C * ENNReal.ofReal (K * cubeGradNorm ω m p u)) := by simp
          _ ≤ (2 : ℝ≥0∞) ^ d * 3 * (C * ENNReal.ofReal (K * cubeGradNorm ω m p u)) :=
            mul_le_mul_left (mul_le_mul_right (show (1 : ℝ≥0∞) ≤ 3 by norm_num) _) _
          _ = _ := by ac_rfl
  · letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    obtain ⟨w, h, hwv, hwg, hb⟩ := triadic_inner_hessian_bound hl hlm v _ hh
    refine ⟨w, h, hwv, hwg, ?_⟩
    let innerCorner : Point d := fun _ => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2)
    have ha := volumeAveragePower_le_normalizedPower
      (openCube innerCorner ((3 : ℝ) ^ m - (3 : ℝ) ^ l)) (by norm_num : (1 : ℝ) ≤ 2)
      (hessMagnitude h.hess) (normalization_mul_two_inv_pow_le_volume_innerCube hl hlm innerCorner)
    calc
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ l) * ((2 : ℝ≥0∞) ^ d *
          normalizedPower m _ 2 (hessMagnitude h.hess)) := mul_le_mul_right ha _
      _ = (2 : ℝ≥0∞) ^ d * (ENNReal.ofReal ((3 : ℝ) ^ l) *
          normalizedPower m _ 2 (hessMagnitude h.hess)) := by ac_rfl
      _ ≤ (2 : ℝ≥0∞) ^ d * (3 * (C * ENNReal.ofReal (K * cubeGradNorm ω m p u))) :=
        mul_le_mul_right hb _
      _ = _ := by ac_rfl

end Rigidity.Continuum
