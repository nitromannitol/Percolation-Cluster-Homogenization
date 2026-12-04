import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientCarrier

/-!
# The real normalized gradient estimate

The nonnegative integral power agrees with the real normalized power when the
Euclidean gradient power is integrable.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open PercolationClusterHomogenization.Continuum
open scoped ENNReal

namespace Rigidity.Continuum

/-- A real closed-cube gradient bound controls the normalized Sobolev gradient. -/
theorem normalizedPower_mollifiedCubeDatumGraph_le_of_real {d : ℕ} (hd : 0 < d)
    {ω : Configuration d} (hP : PartitionEvent ω) (m : ℕ)
    (hU : PartitionResolved ω (originCube d m)) (u : Vertex d → ℝ)
    (ρ : CellKernel d) {t B : ℝ} (ht : 0 < t)
    (hi : IntegrableOn (fun y => ‖gradient (cellMollification
      (originCube d m).toIntegerCube.vertices (cubeDatum hd hP m hU u) ρ.toFun) y‖ ^ t)
      (closedCube m))
    (hb : ((∫ y in closedCube m, ‖gradient (cellMollification
      (originCube d m).toIntegerCube.vertices (cubeDatum hd hP m hU u) ρ.toFun) y‖ ^ t) /
        ((3 : ℝ) ^ m) ^ d) ^ (1 / t) ≤ B) :
    normalizedPower m (triadicOpenCube m
      (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) t
      (gradMagnitude (mollifiedCubeDatumGraph hd hP m hU u ρ (ENNReal.ofReal t)).grad) ≤
        ENNReal.ofReal B := by
  let w := cellMollification (originCube d m).toIntegerCube.vertices (cubeDatum hd hP m hU u) ρ.toFun
  let A : ℝ := ∫ y in closedCube m, ‖gradient w y‖ ^ t
  let N : ℝ := ((3 : ℝ) ^ m) ^ d
  have hN : 0 < N := by dsimp [N]; positivity
  have hA : 0 ≤ A := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hden : cubeNormalization d m = ENNReal.ofReal N := by
    dsimp [cubeNormalization, N]
    rw [← pow_mul, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.mul_comm]
  have hint : (∫⁻ y in closedCube m, ENNReal.ofReal (‖gradient w y‖ ^ t)) =
      ENNReal.ofReal A := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal hi
    exact Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ ≤ ((cubeNormalization d m)⁻¹ *
        ∫⁻ y in closedCube m, ENNReal.ofReal (‖gradient w y‖ ^ t)) ^ (1 / t) :=
      normalizedPower_mollifiedCubeDatumGraph_le hd hP m hU u ρ ht
    _ = ENNReal.ofReal ((A / N) ^ (1 / t)) := by
      rw [hint, hden, ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos hN,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg hA hN.le) (one_div_nonneg.mpr ht.le)]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hb

end Rigidity.Continuum
