import PercolationClusterHomogenization.Proofs.Continuum.ForcedEquation
import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolevAlgebra

/-!
# Reduction to zero-trace divergence data

Subtracting the datum gives the forcing `-a ∇f` for the scalar equation.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The divergence datum obtained by subtracting the Dirichlet datum. -/
def datumForce {d : ℕ} {U : Set (Point d)} (a : ℝ) (f : WeakW1 U 2) :
    Fin d → Point d → ℝ := fun i => (-a) • f.grad i

/-- Every coordinate of the divergence datum is square integrable. -/
theorem datumForce_memLp {d : ℕ} {U : Set (Point d)} (a : ℝ) (f : WeakW1 U 2) :
    ∀ i, MemLp (datumForce a f i) 2 (volume.restrict U) :=
  fun i => (f.grad_memLp i).const_smul (-a)

/-- The L² forcing graph is the scaled datum-gradient graph. -/
theorem forcingGraph_datumForce {d : ℕ} {U : Set (Point d)} (a : ℝ)
    (f : WeakW1 U 2) :
    forcingGraph (datumForce a f) (datumForce_memLp a f) =
      (-a) • graphGradient (graph f) := by
  rw [WithLp.ext_iff]
  funext i
  exact MemLp.toLp_const_smul (-a) (f.grad_memLp i)

/-- The difference of equal-trace graphs has zero trace. -/
theorem hasZeroTrace_sub {d : ℕ} {U : Set (Point d)} (v f : WeakW1 U 2)
    (htrace : SameTrace v f) : HasZeroTrace (v.sub f) := by
  change graph (v.sub f) ∈ closure (Set.range (testGraph (U := U)))
  rw [graph_sub]
  exact htrace

/-- Subtracting the datum gives the zero-trace forced equation. -/
theorem scalar_forced_sub {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (v f : WeakW1 U 2) (hv : IsScalarHarmonic a v) :
    IsScalarForced a (v.sub f) (datumForce a f) (datumForce_memLp a f) :=
  scalar_forced_of_graph_sub v f (v.sub f) (graph_sub v f) _ _
    (forcingGraph_datumForce a f) hv

end
end PercolationClusterHomogenization.Continuum
