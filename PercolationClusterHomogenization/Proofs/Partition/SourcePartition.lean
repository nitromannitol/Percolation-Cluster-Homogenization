import PercolationClusterHomogenization.Proofs.Partition.PartitionCube

/-!
# The partition of Armstrong and Dario, as defined in the paper

The library's partition (`partitionCube`) is built from the good cubes `TriadicCube.goodCubes`,
which start at side `27`. This file defines the partition `𝒫` of Armstrong and Dario exactly as
the paper does, with good cubes from side `3`:

* `TriadicCube.sourceWellConnectedCubes`: the well-connected cubes of Definition 2.6
  (AD18.tex:1028–1035), of every size, with the three-quarter cube `threeQuarterCube` (erratum E4:
  the cube of size `⌊3 size(□)/4⌋` with the center of `□` required at AD18.tex:408 does not exist,
  since that size is even; the library's cube rounds the center down by one half);
* `TriadicCube.sourceGoodCubes`: the good cubes of Definition 2.6 (AD18.tex:1036–1037): side at
  least `3`, well-connected, with well-connected successors;
* `sourcePartitionCube ω x`: the cube `□_𝒫(x)` of Definition 2.9 (AD18.tex:1077–1080), built as in
  the proof of Proposition 2.1 (AD18.tex:632–662): with `Ḡ = stableGood (sourceGoodCubes ω)`
  (the influence set of a cube is the set `𝒦(□)` of AD18.tex:634–640), the largest element of `Ḡ`
  containing `x` which has a successor not in `Ḡ`, and `{x}` if there is none;
* `sourcePartitionClosure ω U`: the closure `cl_𝒫(U)` (AD18.tex:1136–1139);
* `sourceClusterVertices ω U`: the cluster `C_*(U)` (AD18.tex:1140), with `C_*(□)` the union of
  the crossing clusters of `□` (`TriadicCube.crossingCluster`, erratum E3: AD18.tex:1050 asserts a
  unique maximal crossing cluster, which fails for some good cubes of side `3` when `d ≥ 3`).

`sourceClusterVertices` is a total extension: when the clusters `C_*(□_𝒫(z))`, `z ∈ U`, lie in one
cluster of `cl_𝒫(U)` it is the cluster of AD18.tex:1140; otherwise it is the union of the clusters
of `cl_𝒫(U)` meeting them.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- AD18.tex:1028–1035, Definition 2.6: the triadic cubes, of every size, which are
well-connected, relative to their three-quarter cube `threeQuarterCube` (erratum E4). -/
def TriadicCube.sourceWellConnectedCubes (ω : Configuration d) : Set (TriadicCube d) :=
  {Q | Q.wellConnectedIn Q.threeQuarterCube.vertices ω}

/-- AD18.tex:1036–1037, Definition 2.6: a triadic cube is good if its size is at least `3`, it is
well-connected and each of its `3^d` successors is well-connected. -/
def TriadicCube.sourceGoodCubes (ω : Configuration d) : Set (TriadicCube d) :=
  TriadicCube.goodOfWellConnected (TriadicCube.sourceWellConnectedCubes ω)

/-- AD18.tex:661: `Q` is an element of `Ḡ = stableGood (sourceGoodCubes ω)` containing `x` which
has a successor not in `Ḡ`. -/
def IsSourceStoppingAt (ω : Configuration d) (x : Vertex d) (Q : TriadicCube d) : Prop :=
  x ∈ Q.vertices ∧ Q ∈ TriadicCube.stableGood (TriadicCube.sourceGoodCubes ω) ∧
    ∃ digits : Fin d → Fin 3,
      Q.child digits ∉ TriadicCube.stableGood (TriadicCube.sourceGoodCubes ω)

/-- AD18.tex:661: `Q` is the largest cube with `IsSourceStoppingAt ω x`. -/
def IsSourceCellAt (ω : Configuration d) (x : Vertex d) (Q : TriadicCube d) : Prop :=
  IsSourceStoppingAt ω x Q ∧ ∀ R : TriadicCube d, IsSourceStoppingAt ω x R → R.scale ≤ Q.scale

open scoped Classical in
/-- AD18.tex:661–662 and Definition 2.9: the cube `□_𝒫(x)` of the partition of Armstrong and Dario
containing `x`: the largest element of `Ḡ` containing `x` which has a successor not in `Ḡ`, and
`{x}` (the triadic cube of scale `0` at `x`) if there is no such cube. -/
noncomputable def sourcePartitionCube (ω : Configuration d) (x : Vertex d) : TriadicCube d :=
  if h : ∃ Q : TriadicCube d, IsSourceCellAt ω x Q then Classical.choose h else ⟨0, x⟩

open scoped Classical in
/-- AD18.tex:1136–1139: the closure `cl_𝒫(U) = ⋃_{z ∈ U} □_𝒫(z)` of a finite set for the
partition of Armstrong and Dario. -/
noncomputable def sourcePartitionClosure (ω : Configuration d) (U : Finset (Vertex d)) :
    Finset (Vertex d) :=
  U.biUnion fun z => (sourcePartitionCube ω z).toIntegerCube.vertices

open scoped Classical in
/-- AD18.tex:1140: the cluster `C_*(U)` for the partition of Armstrong and Dario: the points of
`cl_𝒫(U)` joined inside `cl_𝒫(U)` by open edges to a point of `C_*(□_𝒫(z))` for some `z ∈ U`,
with `C_*(□)` the union of the crossing clusters of `□` (erratum E3). When the clusters
`C_*(□_𝒫(z))`, `z ∈ U`, lie in one cluster of `cl_𝒫(U)`, this is the maximal cluster of
`cl_𝒫(U)` containing them, as in the source; otherwise it is the union of the clusters of
`cl_𝒫(U)` meeting them (a total extension). -/
noncomputable def sourceClusterVertices (ω : Configuration d) (U : Finset (Vertex d)) :
    Finset (Vertex d) :=
  (sourcePartitionClosure ω U).filter fun y =>
    ∃ z ∈ U, ∃ x ∈ (sourcePartitionCube ω z).crossingCluster ω,
      (openIn ω ↑(sourcePartitionClosure ω U)).Reachable x y

end Rigidity.Percolation
