import PercolationClusterHomogenization.Proofs.Conductance.ClusterEdgesEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralMuTest

/-!
# Testing a harmonic function in the weighted `μ` on a subcube of `ℤᵈ`

Let `U` be a triadic cube of `ℤᵈ`, `a` an environment with conductances in `{0} ∪ [λ, 1]`, `u`
harmonic for `−∇·a∇` on `C_*(U)` at the vertices whose lattice neighbours lie in `U`
(`envCubeHarmonic`), and `T ⊆ U` a triadic cube resolved by the partition. On the partition event
`C_*(T) ⊆ C_*(U)` and `u` restricted to `C_*(T)` is a competitor in the definition of `μ(T, q)`
(Armstrong and Dario, Definition 4.1; `restrict_mem_envCubeHarmonic`), its weighted Dirichlet form
is at most the weighted energy density of the cluster conductance of `U` summed over `T`
(`envForm_le_sum_envCubeEnergy`), and its coarse pairing is the pairing of `q` with the increments
of the coarsened function over the edges inside `T` (`cubeCoarsePairing_restrict`, which does not
involve the conductances). This is the test of Step 1 of the proof of Lemma 6.2 of the source,
display (6.9), with conductances (`envCubeMu_le_test`). The statement is that of the unit
`cubeMu_le_test` with `ω := openEdges a` and no constant: the weights enter only through the
energy density.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Restriction to a resolved subcube preserves weighted harmonicity.** -/
theorem restrict_mem_envCubeHarmonic (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {T U : TriadicCube d}
    (hTU : T.vertices ⊆ U.vertices) (hT : PartitionResolved (openEdges a) T)
    (hscale : T.scale ≤ U.scale) {u : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x) ∈ envCubeHarmonic a U) :
    (fun x : ↥(crossingClusterVertices (openEdges a) T) => u x) ∈ envCubeHarmonic a T := by
  have hsub := crossingClusterVertices_subset_of_resolved hd hP hT hTU hscale
  have h := cubeRestrictExt_mem_envCubeHarmonic hTU hsub hu
  have e : cubeRestrictExt T (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x) =
      fun x : ↥(crossingClusterVertices (openEdges a) T) => u x := by
    funext x
    exact cubeExtend_apply_of_mem _ (hsub x.2)
  rw [e] at h
  exact h

/-- **The weighted `μ` test on a resolved subcube** (Armstrong and Dario, display (6.9)), in every
dimension. -/
theorem envCubeMu_le_test (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {T U : TriadicCube d}
    (hTU : T.vertices ⊆ U.vertices) (hT : PartitionResolved (openEdges a) T)
    (hscale : T.scale ≤ U.scale) {u : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x) ∈ envCubeHarmonic a U)
    (q : Fin d → ℝ) :
    envCubeMu a T q ≤
      (∑ y ∈ T.toIntegerCube.vertices, envCubeEnergy a U u y) / T.latticeVolume / 2 -
        ∑ i : Fin d, q i * ((∑ x ∈ T.toIntegerCube.vertices,
          (if x + unit i ∈ T.toIntegerCube.vertices then
            u (partitionAnchor (openEdges a) (x + unit i)) -
              u (partitionAnchor (openEdges a) x) else 0)) / T.latticeVolume) := by
  have hvol := T.latticeVolume_pos
  have h1 := envCubeMu_le hd hP hT q (restrict_mem_envCubeHarmonic hd hP hTU hT hscale hu)
  have h2 := envForm_le_sum_envCubeEnergy hd hP hT hTU hscale u
  rw [cubeCoarsePairing_restrict hd hP hT q u] at h1
  refine h1.trans ?_
  have e : ∑ i : Fin d, q i * ((∑ x ∈ T.toIntegerCube.vertices,
      (if x + unit i ∈ T.toIntegerCube.vertices then
        u (partitionAnchor (openEdges a) (x + unit i)) -
          u (partitionAnchor (openEdges a) x) else 0)) / T.latticeVolume) =
      (∑ i : Fin d, q i * ∑ x ∈ T.toIntegerCube.vertices,
        (if x + unit i ∈ T.toIntegerCube.vertices then
          u (partitionAnchor (openEdges a) (x + unit i)) -
            u (partitionAnchor (openEdges a) x) else 0)) / T.latticeVolume := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  set X := ∑ i : Fin d, q i * ∑ x ∈ T.toIntegerCube.vertices,
    (if x + unit i ∈ T.toIntegerCube.vertices then
      u (partitionAnchor (openEdges a) (x + unit i)) -
        u (partitionAnchor (openEdges a) x) else 0)
  set E := ∑ y ∈ T.toIntegerCube.vertices, envCubeEnergy a U u y
  rw [show E / T.latticeVolume / 2 - X / T.latticeVolume = (E / 2 - X) / T.latticeVolume by ring]
  exact div_le_div_of_nonneg_right (by linarith) hvol.le

end Rigidity.Conductance
