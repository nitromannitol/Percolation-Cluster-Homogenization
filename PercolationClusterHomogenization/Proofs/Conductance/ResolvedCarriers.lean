import PercolationClusterHomogenization.Proofs.Conductance.CubeTools
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeEnergy

/-!
# The carriers of the crossing cluster and of `A_*(U)` on resolved cubes

The crossing cluster `C_*(□)` (AD18.tex:1050, 1140, under erratum E3) is a union of open
components, filtered to the cube by `crossingClusterVertices`; it is a total extension of the
source object, which may be empty or disconnected off the source domain. On the partition event
and for a resolved cube the source object exists and is unique: the crossing cluster is nonempty,
connected, and the open component in the cube of each of its crossing roots
(`Rigidity.Percolation.crossingCluster_unique_of_resolved`). For the weighted quantities of
Definition 4.1 this gives the carriers on the same cubes: `cl_𝒫(U) = U`, and `C_*(U)` is the
crossing cluster (`Rigidity.Conductance.envCluster_unique_of_resolved`).
-/

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Percolation

variable {d : ℕ}

/-- **The crossing cluster of a resolved cube** (AD18.tex:1140 with erratum E3: there the source
object `C_*(U)` exists and is unique). On the partition event, the crossing cluster of a resolved
cube is nonempty, any two of its points are joined by open edges inside it, and it is the open
component in `U` of each of its crossing roots. -/
theorem crossingCluster_unique_of_resolved (hd : 0 < d) {ω : Configuration d}
    (hP : PartitionEvent ω) {U : TriadicCube d} (hU : PartitionResolved ω U) :
    (U.crossingCluster ω).Nonempty ∧
      (∀ x ∈ U.crossingCluster ω, ∀ y ∈ U.crossingCluster ω,
        (openIn ω (U.crossingCluster ω)).Reachable x y) ∧
      ∀ root, IsCrossingRoot ω U.vertices (fun i => ↑(U.toIntegerCube.lowerFace i))
          (fun i => ↑(U.toIntegerCube.upperFace i)) root →
        ∀ y, y ∈ U.crossingCluster ω ↔ (openIn ω U.vertices).Reachable root y := by
  have hz := U.center_mem
  have hG := mem_goodCubes_of_partitionCube_le hP hz (hU _ hz)
  obtain ⟨r₀, hr₀⟩ := (U.wellConnectedIn_threeQuarter_iff ω).1 hG.2.1.2
  have hs : 2 ≤ U.scale := hG.2.1.1
  refine ⟨⟨r₀, hr₀.mem_crossingCluster⟩, fun x hx y hy => ?_, fun root hroot y => ?_⟩
  · have h := hr₀.reachable_of_mem_crossingCluster hd hs hx hy
    have h2 : (openIn ω (U.vertices ∩ Set.univ)).Reachable x y := by
      rwa [Set.inter_univ]
    have h' := TriadicCube.reachable_crossingCluster_inter hx h2
    rwa [Set.inter_univ] at h'
  · have hroot₀ := hr₀.reachable_of_isCrossingRoot hd hs hroot
    constructor
    · rintro ⟨r, hr, hry⟩
      exact hroot₀.symm.trans ((hr₀.reachable_of_isCrossingRoot hd hs hr).trans hry)
    · intro hy
      exact ⟨root, hroot, hy⟩

end Rigidity.Percolation

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The carriers of `A_*(U)` on a resolved cube.** On the partition event, for a resolved cube
`U`, `cl_𝒫(U) = U` and `C_*(U)` is the crossing cluster of `U`: nonempty and connected. -/
theorem envCluster_unique_of_resolved (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) :
    envClosure a U.toIntegerCube.vertices = U.toIntegerCube.vertices ∧
      (∀ x, x ∈ envCluster a U.toIntegerCube.vertices ↔ x ∈ U.crossingCluster (openEdges a)) ∧
      (envCluster a U.toIntegerCube.vertices).Nonempty ∧
      ∀ x ∈ envCluster a U.toIntegerCube.vertices, ∀ y ∈ envCluster a U.toIntegerCube.vertices,
        (openIn (openEdges a) ↑(envCluster a U.toIntegerCube.vertices)).Reachable x y := by
  have hS := envCluster_eq_crossingClusterVertices hd hP hU
  obtain ⟨hne, hconn, -⟩ := crossingCluster_unique_of_resolved hd hP hU
  have hset : (↑(crossingClusterVertices (openEdges a) U) : Set (Vertex d)) =
      U.crossingCluster (openEdges a) := by
    ext z
    rw [Finset.mem_coe, mem_crossingClusterVertices]
  refine ⟨partitionClosure_toIntegerCube_vertices_eq hP hU, fun x => ?_, ?_, ?_⟩
  · rw [hS, mem_crossingClusterVertices]
  · obtain ⟨y, hy⟩ := hne
    exact ⟨y, by rw [hS]; exact mem_crossingClusterVertices.2 hy⟩
  · intro x hx y hy
    rw [hS] at hx hy ⊢
    rw [hset]
    exact hconn x (mem_crossingClusterVertices.1 hx) y (mem_crossingClusterVertices.1 hy)

end Rigidity.Conductance
