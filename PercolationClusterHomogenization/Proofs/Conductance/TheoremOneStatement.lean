import PercolationClusterHomogenization.Proofs.Conductance.Ahom
import PercolationClusterHomogenization.Proofs.Conductance.CubeTools
import PercolationClusterHomogenization.Proofs.Conductance.Occupation
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedDirichlet
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralDatumBounds
import PercolationClusterHomogenization.Proofs.Dirichlet.LayerEnergy

/-!
# The statement of Theorem 1 with conductances in `{0} ∪ [λ, 1]`

The two definitions of the approved statement of part H (AD18.tex:428–455): the weak
`ā`-harmonicity of a weak Sobolev graph, with `ā = envAhom h`, and the statement
`EnvCubeContinuumHomogenizationError d lam prob p'` of Theorem 1 for the conductances in
`{0} ∪ [λ, 1]` with the continuum homogenized solution. The theorem
`envCubeContinuumHomogenizationError_holds` is not part of this file.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- AD18.tex:442: `ā`-harmonic in the weak form of `IsHomogenizedHarmonic`, with `ā = envAhom h`. -/
def IsEnvHomogenizedHarmonic [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {U : Set (Point d)} (v : WeakW1 U 2) : Prop :=
  ∀ w : H1Product U, w ∈ closure (Set.range (testGraph (U := U))) →
    (∫ x in U, ∑ i, (w i.succ) x * ∑ j, envAhom h i j * v.grad j x) = 0

/-- **Armstrong and Dario, Theorem 1 (AD18.tex:428–455), conductances in `{0} ∪ [λ, 1]`, with the
continuum homogenized solution.** The constants `s, α, C` are chosen before the law `P₀` and depend
only on `d, λ, 𝔭, p'` (line 430); `C⁻¹ I ≤ ā ≤ C I` (line 432), here in the scalar form `ā = σ I`
with `C⁻¹ ≤ σ ≤ C` (the invariance of `ā` under permutations and reflections of the axes, line
3188); `𝒳 ≤ O_s(C)` (line 436).
For `3^m ≥ 𝒳` and `u` with `−∇·a∇u = 0` in `C_*(□_m) \ ∂□_m` (line 440): (1.13) `u_hom = u` at the
points of `C_*(□_m)` on the boundary of the real cube, (1.14) the energy bound in the homogeneous
form `C M²`, normalized by `|□_m| = 3^{dm}`, and (1.15) the `L²` error bound, with
`M = cubeGradNorm`, the norm of `∇u 1_{a ≠ 0}` (line 447). The conclusions `PartitionEvent` and
`PartitionResolved` are inherited from the unit statement `CubeContinuumHomogenizationError`; they
hold above an enlarged scale. -/
def EnvCubeContinuumHomogenizationError (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1)
    (prob : unitInterval) (p' : ℝ) : Prop :=
  ∃ s α C : ℝ, 0 < s ∧ 0 < α ∧ 0 < C ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∃ σ : ℝ, C⁻¹ ≤ σ ∧ σ ≤ C ∧ envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 0 ≤ X a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) X s C ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ m : ℕ, X a ≤ 3 ^ m →
        PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) ⟨m, 0⟩ ∧
          ∀ u : Vertex d → ℝ,
            (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x) ∈
              envCubeHarmonic a ⟨m, 0⟩ →
            ∃ (uHom : Point d → ℝ)
              (v : WeakW1 (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) 2),
              ContinuousOn uHom
                (closure (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))) ∧
              v.value =ᵐ[volume.restrict
                (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))] uHom ∧
              IsEnvHomogenizedHarmonic h v ∧
              (∀ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
                x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube →
                  uHom (fun i => (x i : ℝ)) = u x) ∧
              (∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
                  ∑ i, v.grad i y ^ 2) / ((3 : ℝ) ^ m) ^ d ≤
                C * cubeGradNorm (openEdges a) m p' u ^ 2 ∧
              (3 : ℝ) ^ (-(m : ℝ)) *
                  √((∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
                      (u x - uHom (fun i => (x i : ℝ))) ^ 2) / ((3 : ℝ) ^ m) ^ d) ≤
                C * (3 : ℝ) ^ (-(α * m)) * cubeGradNorm (openEdges a) m p' u

end Rigidity.Conductance
