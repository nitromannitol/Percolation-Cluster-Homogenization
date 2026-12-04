import PercolationClusterHomogenization.Proofs.Continuum.SmoothSobolevGraph
import PercolationClusterHomogenization.Proofs.Continuum.CellMollification

/-!
# The Sobolev graph of a mollified cell datum

The finite cell extension has compact support, and its mollification therefore gives
an explicit weak Sobolev graph after changing to coordinate space.
-/

open MeasureTheory Set LatticeProb.Percolation
open scoped Convolution ENNReal

namespace Rigidity.Continuum

/-- A finite cell extension has compact support. -/
theorem hasCompactSupport_cellExtension {d : ℕ} (D : Finset (Vertex d)) (f : Vertex d → ℝ) :
    HasCompactSupport (cellExtension D f) := by
  classical
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hc (z : Vertex d) : HasCompactSupport ((unitCell z).indicator (fun _ => f z)) := by
    let B : Set (Fin d → ℝ) := Set.pi Set.univ
      (fun i => Set.Icc ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2))
    have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    have hK : IsCompact (e.symm '' B) := hB.image e.symm.continuous
    apply HasCompactSupport.intro hK
    intro x hx
    rw [Set.indicator_of_notMem]
    intro hcell
    apply hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    intro i _
    exact ⟨(hcell i).1.le, (hcell i).2⟩
  unfold cellExtension
  induction D using Finset.induction_on with
  | empty =>
    have heq : (fun x : EuclideanSpace ℝ (Fin d) => ∑ z ∈ (∅ : Finset (Vertex d)),
        (unitCell z).indicator (fun _ => f z) x) = 0 := by
      funext x
      simp only [Finset.sum_empty, Pi.zero_apply]
    rw [heq]
    exact HasCompactSupport.zero
  | @insert z D hz ih =>
    have heq : (fun x : EuclideanSpace ℝ (Fin d) => ∑ y ∈ insert z D,
        (unitCell y).indicator (fun _ => f y) x) =
          (unitCell z).indicator (fun _ => f z) +
            (fun x => ∑ y ∈ D, (unitCell y).indicator (fun _ => f y) x) := by
      funext x
      simp only [Finset.sum_insert hz, Pi.add_apply]
    rw [heq]
    exact (hc z).add ih


/-- The mollified finite cell datum has compact support. -/
theorem hasCompactSupport_cellMollification {d : ℕ} (D : Finset (Vertex d))
    (f : Vertex d → ℝ) (ρ : CellKernel d) :
    HasCompactSupport (cellMollification D f ρ.toFun) := by
  change HasCompactSupport (cellExtension D f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ.toFun)
  exact HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (hasCompactSupport_cellExtension D f) ρ.compactSupport

/-- The smooth mollified datum defines a Sobolev graph in coordinate space. -/
noncomputable def mollifiedSobolevGraph {d : ℕ} (D : Finset (Vertex d))
    (f : Vertex d → ℝ) (ρ : CellKernel d) (U : Set (Fin d → ℝ))
    (hU : MeasurableSet U) (p : ℝ≥0∞) :
    PercolationClusterHomogenization.Continuum.WeakW1 U p := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let w := cellMollification D f ρ.toFun
  exact PercolationClusterHomogenization.Continuum.smoothSobolevGraph U hU p (w ∘ e.symm)
    ((contDiff_cellMollification D f ρ.smooth ρ.compactSupport).comp e.symm.contDiff)
    ((hasCompactSupport_cellMollification D f ρ).comp_homeomorph e.symm.toHomeomorph)


/-- The value of the weak graph is the original mollification in coordinate space. -/
theorem mollifiedSobolevGraph_value {d : ℕ} (D : Finset (Vertex d))
    (f : Vertex d → ℝ) (ρ : CellKernel d) (U : Set (Fin d → ℝ))
    (hU : MeasurableSet U) (p : ℝ≥0∞) :
    (mollifiedSobolevGraph D f ρ U hU p).value =
      cellMollification D f ρ.toFun ∘ (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin d => ℝ)).symm := rfl

/-- The coordinates of the weak gradient are the classical partial derivatives. -/
theorem mollifiedSobolevGraph_grad {d : ℕ} (D : Finset (Vertex d))
    (f : Vertex d → ℝ) (ρ : CellKernel d) (U : Set (Fin d → ℝ))
    (hU : MeasurableSet U) (p : ℝ≥0∞) (i : Fin d) :
    (mollifiedSobolevGraph D f ρ U hU p).grad i =
      PercolationClusterHomogenization.Continuum.partialDeriv i
        (cellMollification D f ρ.toFun ∘ (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin d => ℝ)).symm) := rfl

end Rigidity.Continuum
