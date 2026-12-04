import PercolationClusterHomogenization.Proofs.Continuum.MollifiedCubeDatumGraph

/-!
# Normalized gradient across the coordinate carriers

The Sobolev gradient power on the open coordinate cube is bounded by the
Euclidean gradient power on the closed cube with the same lattice normalization.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open PercolationClusterHomogenization.Continuum
open scoped ENNReal

namespace Rigidity.Continuum

/-- The normalized coordinate power is bounded by the Euclidean closed-cube power. -/
theorem normalizedPower_mollifiedCubeDatumGraph_le {d : ℕ} (hd : 0 < d)
    {ω : Configuration d} (hP : PartitionEvent ω) (m : ℕ)
    (hU : PartitionResolved ω (originCube d m)) (u : Vertex d → ℝ)
    (ρ : CellKernel d) {t : ℝ} (ht : 0 < t) :
    let corner : Point d := fun _ => -(((3 : ℝ) ^ m - 1) / 2)
    let f := mollifiedCubeDatumGraph hd hP m hU u ρ (ENNReal.ofReal t)
    let w := cellMollification (originCube d m).toIntegerCube.vertices (cubeDatum hd hP m hU u) ρ.toFun
    normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) ≤
      ((cubeNormalization d m)⁻¹ *
        ∫⁻ y in closedCube m, ENNReal.ofReal (‖gradient w y‖ ^ t)) ^ (1 / t) := by
  dsimp only
  let U := triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
  let f := mollifiedCubeDatumGraph hd hP m hU u ρ (ENNReal.ofReal t)
  let w := cellMollification (originCube d m).toIntegerCube.vertices (cubeDatum hd hP m hU u) ρ.toFun
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let F : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal (|gradMagnitude f.grad x| ^ t)
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin d) => WithLp.ofLp y) :=
    E.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hsub : (fun y : EuclideanSpace ℝ (Fin d) => WithLp.ofLp y) ⁻¹' U ⊆ closedCube m := by
    intro y hy i
    have hy' := hy
    change WithLp.ofLp y ∈ triadicOpenCube m
      (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) at hy'
    rw [centered_triadicOpenCube] at hy'
    exact (hy' i).le
  have hF (y : EuclideanSpace ℝ (Fin d)) : F (WithLp.ofLp y) =
      ENNReal.ofReal (‖gradient w y‖ ^ t) := by
    dsimp [F, f, w]
    rw [gradMagnitude_mollifiedCubeDatumGraph]
    simp only [PiLp.coe_symm_continuousLinearEquiv, WithLp.toLp_ofLp, abs_norm]
  have htrans : (∫⁻ x in U, F x) =
      ∫⁻ y in (fun y : EuclideanSpace ℝ (Fin d) => WithLp.ofLp y) ⁻¹' U,
        ENNReal.ofReal (‖gradient w y‖ ^ t) := by
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb hemb F U]
    exact lintegral_congr hF
  change ((cubeNormalization d m)⁻¹ * ∫⁻ x in U, F x) ^ (1 / t) ≤ _
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr ht.le)
  apply mul_le_mul_right
  rw [htrans]
  exact lintegral_mono_set hsub

end Rigidity.Continuum
