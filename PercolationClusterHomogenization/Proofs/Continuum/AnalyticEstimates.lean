import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure
import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy

/-!
# Analytic estimates for scalar equations on cubes

The propositions below specify separate higher-integrability and interior-Hessian estimates.
They are interfaces for analytic results and are not asserted as proved.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- A divergence datum, represented by its coordinate L² classes. -/
def forcingGraph {d : ℕ} {U : Set (Point d)} (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) : GradientL2 U :=
  WithLp.toLp 2 (fun i => (hF i).toLp (F i))

/-- The zero-trace equation with divergence-form forcing. -/
def IsScalarForced {d : ℕ} {U : Set (Point d)} (a : ℝ) (u : WeakW1 U 2)
    (F : Fin d → Point d → ℝ) (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) : Prop :=
  ∀ w : H1Product U, w ∈ closure (Set.range (testGraph (U := U))) →
    a * inner ℝ (graphGradient (graph u)) (graphGradient w) =
      inner ℝ (forcingGraph F hF) (graphGradient w)

/-- The zero-trace cube Meyers estimate with an independent divergence datum.
The exponent and constant are fixed before the cube, function, and forcing. -/
def CubeDivergenceMeyers (d : ℕ) (a t : ℝ) : Prop :=
  ∃ r : ℝ, 2 < r ∧ r < t ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
    ∀ (m : ℕ) (corner : Point d) (u : WeakW1 (triadicOpenCube m corner) 2)
      (F : Fin d → Point d → ℝ)
      (hF2 : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m corner))),
      HasZeroTrace u → IsScalarForced a u F hF2 →
      (∀ i, MemLp (F i) (ENNReal.ofReal r) (volume.restrict (triadicOpenCube m corner))) →
      MemLp u.value (ENNReal.ofReal r) (volume.restrict (triadicOpenCube m corner)) ∧
      (∀ i, MemLp (u.grad i) (ENNReal.ofReal r)
        (volume.restrict (triadicOpenCube m corner))) ∧
      normalizedPower m (triadicOpenCube m corner) r (gradMagnitude u.grad) ≤
        K * (normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude u.grad) +
          normalizedPower m (triadicOpenCube m corner) r (gradMagnitude F))

/-- An open axis-parallel cube of a specified side length. -/
def openCube {d : ℕ} (corner : Point d) (side : ℝ) : Set (Point d) :=
  {x | ∀ i, corner i < x i ∧ x i < corner i + side}

/-- Distance from a cube to the boundary of its outer cube in the coordinate maximum metric. -/
def cubeBoundaryDistance {d : ℕ} (Q Q' : Set (Point d)) : ℝ :=
  sInf {s | ∃ x ∈ Q', ∃ y ∈ frontier Q, s = dist x y}

/-- The local Hessian estimate, controlled by the outer L² gradient.
The normalizing volume is always that of the outer cube. -/
def CubeInteriorHessianEstimate (d : ℕ) (a : ℝ) : Prop :=
  ∃ K : ℝ≥0∞, K < ⊤ ∧
    ∀ (m : ℕ) (corner : Point d) (v : WeakW1 (triadicOpenCube m corner) 2),
      IsScalarHarmonic a v →
      ∀ (innerCorner : Point d) (side : ℝ), 0 < side →
        IsCompact (closure (openCube innerCorner side)) →
        closure (openCube innerCorner side) ⊆ triadicOpenCube m corner →
        ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
          w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
          (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
          ENNReal.ofReal (cubeBoundaryDistance (triadicOpenCube m corner)
              (openCube innerCorner side)) *
            normalizedPower m (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤
          K * normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude v.grad)

end
end PercolationClusterHomogenization.Continuum
