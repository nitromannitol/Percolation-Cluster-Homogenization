import PercolationClusterHomogenization.Proofs.Continuum.GradientCoordinateBridge
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientUniform
import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure

/-!
# The mollified boundary datum on the open cube

The smooth boundary datum constructed from the geometric partition determines a
weak Sobolev graph on the corresponding open real cube.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped ENNReal

namespace Rigidity.Continuum

/-- The Sobolev graph of the actual mollified boundary datum. -/
noncomputable def mollifiedCubeDatumGraph {d : ℕ} (hd : 0 < d) {ω : Configuration d}
    (hP : PartitionEvent ω) (m : ℕ) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) (p : ℝ≥0∞) :
    PercolationClusterHomogenization.Continuum.WeakW1
      (PercolationClusterHomogenization.Continuum.triadicOpenCube m
        (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) p :=
  mollifiedSobolevGraph (originCube d m).toIntegerCube.vertices (cubeDatum hd hP m hU u) ρ _
    (PercolationClusterHomogenization.Continuum.isOpen_triadicOpenCube _ _).measurableSet p

/-- The magnitude of the datum's weak gradient is the magnitude used in the continuum
mollification estimate. -/
theorem gradMagnitude_mollifiedCubeDatumGraph {d : ℕ} (hd : 0 < d) {ω : Configuration d}
    (hP : PartitionEvent ω) (m : ℕ) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) (p : ℝ≥0∞) (x : Fin d → ℝ) :
    PercolationClusterHomogenization.Continuum.gradMagnitude
        (mollifiedCubeDatumGraph hd hP m hU u ρ p).grad x =
      ‖gradient (cellMollification (originCube d m).toIntegerCube.vertices
        (cubeDatum hd hP m hU u) ρ.toFun)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm x)‖ :=
  gradMagnitude_mollifiedSobolevGraph _ _ _ _ _ _ _

end Rigidity.Continuum
