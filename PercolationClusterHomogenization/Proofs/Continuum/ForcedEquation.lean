import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates

/-!
# Subtracting Dirichlet data from a scalar equation

The difference graph solves a divergence-form equation with the gradient of the datum as
forcing.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- The difference of a harmonic solution and its datum solves the forced equation. -/
theorem scalar_forced_of_graph_sub {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (v f u : WeakW1 U 2) (hgraph : graph u = graph v - graph f)
    (F : Fin d → Point d → ℝ) (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (hforcing : forcingGraph F hF = (-a) • graphGradient (graph f))
    (hv : IsScalarHarmonic a v) : IsScalarForced a u F hF := by
  intro w hw
  have hz := hv w hw
  rw [hgraph, graphGradient_sub, inner_sub_left, hforcing, inner_smul_left]
  simp only [RCLike.conj_to_real, neg_mul]
  linarith

end PercolationClusterHomogenization.Continuum
