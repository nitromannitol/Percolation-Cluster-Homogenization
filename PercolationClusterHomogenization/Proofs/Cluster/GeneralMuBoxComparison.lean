import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxLocalOptimizer

/-!
# Local and global variations on a common box cluster

On the agreement event the global partition closure is the box and
the local and global clusters agree. Their first variations then
act on one harmonic space, with the local pairing restricted to the
trim.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {B : IntegerCube d} {m n : ℕ}

theorem boxLocalCoarsen_eq_partitionClosureCoarsen_cast
    (hC : boxLocalCrossingClusterVertices ω B n = partitionClosureClusterVertices ω B.vertices)
    (u : FiniteClusterFun (boxLocalCrossingClusterVertices ω B n)) {x : Vertex d}
    (hx : localCappedPartitionCube ω ↑B.vertices n x = partitionCube ω x) :
    boxLocalCoarsen ω B n u x =
      partitionClosureCoarsen ω B.vertices (cast (congrArg FiniteClusterFun hC) u) x := by
  rw [boxLocalCoarsen, boxLocalCappedAnchor, hx, ← partitionAnchor,
    partitionClosureCoarsen, finiteClusterEval_cast hC]

/-- The local minimizer, transported to the closure cluster on agreement,
satisfies the first variation with the global coarsening restricted to
the trim. -/
theorem translatedCubeLocalMuMinimizer_cast_spec
    {z : Vertex d} (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    (hA : ω ∈ boxLocalCappedStrictEvent (translatedCube m z) n)
    (hcl : partitionClosure ω (translatedCube m z).vertices = (translatedCube m z).vertices)
    (hC : boxLocalCrossingClusterVertices ω (translatedCube m z) n =
      partitionClosureClusterVertices ω (translatedCube m z).vertices)
    (hagree : ∀ x ∈ ((translatedCube m z).triadicTrim n).vertices,
      localCappedPartitionCube ω ↑(translatedCube m z).vertices n x = partitionCube ω x)
    (q : Fin d → ℝ) :
    let B := translatedCube m z
    let v := cast (congrArg FiniteClusterFun hC) (translatedCubeLocalMuMinimizer ω z hd hn hz q)
    v ∈ partitionClosureHarmonic ω B.vertices ∧
      ∀ w ∈ partitionClosureHarmonic ω B.vertices,
        finiteClusterForm ω (partitionClosureClusterVertices ω B.vertices) w v =
          latticeEdgePairing (B.triadicTrim n).vertices (fun _ => q)
            (partitionClosureCoarsen ω B.vertices w) := by
  let B := translatedCube m z
  let u := translatedCubeLocalMuMinimizer ω z hd hn hz q
  let v := cast (congrArg FiniteClusterFun hC) u
  have hHarm (w : FiniteClusterFun (boxLocalCrossingClusterVertices ω B n)) :
      cast (congrArg FiniteClusterFun hC) w ∈ partitionClosureHarmonic ω B.vertices ↔
        w ∈ boxLocalHarmonic ω B n := by
    have hclB : partitionClosure ω B.vertices = B.vertices := hcl
    have htests : ({x | ∀ y : Vertex d, (nearestNeighborGraph d).Adj x y →
        y ∈ partitionClosure ω B.vertices} : Set (Vertex d)) =
        {x | ∀ y : Vertex d, (nearestNeighborGraph d).Adj x y → y ∈ B.vertices} := by
      rw [hclB]
    simp only [partitionClosureHarmonic, boxLocalHarmonic, htests]
    exact finiteClusterHarmonicOn_cast_iff hC _ w
  obtain ⟨hu, hf⟩ := translatedCubeLocalMuMinimizer_spec hd hn hz hA q
  refine ⟨(hHarm u).2 hu, ?_⟩
  intro w hw
  let w' := cast (congrArg FiniteClusterFun hC.symm) w
  have hwcast : cast (congrArg FiniteClusterFun hC) w' = w := finiteClusterFun_cast_cancel hC w
  have hw' : w' ∈ boxLocalHarmonic ω B n :=
    (hHarm w').1 (hwcast.symm ▸ hw)
  have hform := finiteClusterForm_cast (ω := ω) hC w' u
  rw [hwcast] at hform
  have hcoarsen (x : Vertex d) (hx : x ∈ (B.triadicTrim n).vertices) :
      boxLocalCoarsen ω B n w' x = partitionClosureCoarsen ω B.vertices w x := by
    rw [boxLocalCoarsen_eq_partitionClosureCoarsen_cast hC w' (hagree x hx), hwcast]
  change finiteClusterForm ω (partitionClosureClusterVertices ω B.vertices) w v = _
  rw [hform, hf _ hw', boxLocalMuPairing_apply]
  unfold latticeEdgePairing
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hxi
  · rw [hcoarsen _ hx, hcoarsen _ hxi]
  · rfl

/-- The energy in (4.44), normalized by the original box volume and
set to zero when the two clusters differ. -/
noncomputable def translatedCubeMuEnergyDiscrepancy (ω : Configuration d) {m n : ℕ} (z : Vertex d)
    (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (q : Fin d → ℝ) : ℝ :=
  let B := translatedCube m z
  if hC : boxLocalCrossingClusterVertices ω B n = partitionClosureClusterVertices ω B.vertices then
    let u := partitionClosureMuMinimizer ω B.vertices hd B.latticeConnected q
    let v := cast (congrArg FiniteClusterFun hC) (translatedCubeLocalMuMinimizer ω z hd hn hz q)
    let e := u - v
    finiteClusterForm ω (partitionClosureClusterVertices ω B.vertices) e e / B.vertices.card
  else 0

theorem translatedCubeMuEnergyDiscrepancy_nonneg {z : Vertex d}
    (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (q : Fin d → ℝ) :
    0 ≤ translatedCubeMuEnergyDiscrepancy ω z hd hn hz q := by
  dsimp only [translatedCubeMuEnergyDiscrepancy]
  split_ifs
  · exact div_nonneg (finiteClusterForm_self_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- The mean lattice gradient discrepancy on the trim, using the two
optimizers' respective anchor maps. -/
noncomputable def translatedCubeMuGradientDiscrepancy (ω : Configuration d) {m n : ℕ} (z : Vertex d)
    (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (q : Fin d → ℝ) : ℝ :=
  let B := translatedCube m z
  let D := (B.triadicTrim n).vertices
  let f := partitionClosureCoarsen ω B.vertices (partitionClosureMuMinimizer ω B.vertices hd B.latticeConnected q)
  let g := boxLocalCoarsen ω B n (translatedCubeLocalMuMinimizer ω z hd hn hz q)
  (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D (f - g) x) / D.card

end Rigidity.Percolation
