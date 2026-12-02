import PercolationClusterHomogenization.Proofs.Continuum.PathGradient
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralLemmaSixTwo
import PercolationClusterHomogenization.Proofs.Partition.Local
import PercolationClusterHomogenization.Percolation.SlabRectangularConnectivity
import PercolationClusterHomogenization.Proofs.Dirichlet.BoundaryLayer

/-!
# Sharp lattice donors for boundary interpolation

The lattice oscillation is controlled by gradients in the unit neighborhood.
A path to the donor's anchor controls the boundary term by the gradients
in the neighboring partition cells.
-/

namespace Rigidity.Continuum

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.Dirichlet Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {m : ℕ}

/-- Cube vertices within sup-distance one of a lattice vertex. -/
noncomputable def donorUnitVertices (m : ℕ) (x : Vertex d) : Finset (Vertex d) :=
  (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices.filter fun y => ∀ i, |y i - x i| ≤ 1

/-- Cluster vertices in partition cells at sup-distance at most one from
that of the base point. -/
noncomputable def donorNearCellVertices (ω : Configuration d) (m : ℕ) (x : Vertex d) :
    Finset (Vertex d) :=
  (crossingClusterVertices ω ⟨m, 0⟩).filter fun y =>
    (partitionCube ω y).Near (partitionCube ω x)

/-- The source's boundary-cluster gradient sum for a base point. -/
noncomputable def donorBoundaryGradientSum (ω : Configuration d) (m : ℕ)
    (u : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  ∑ y ∈ donorNearCellVertices ω m x,
    gradNormIn (openGraph ω) (crossingClusterVertices ω ⟨m, 0⟩) u y

/-- The anchor path of a donor stays in the source's one-hop neighborhood
of the base partition cell. -/
def DonorAnchorSupport (ω : Configuration d) (m : ℕ) (x z : Vertex d) : Prop :=
  JoinedWithin ω ↑(donorNearCellVertices ω m x) z (partitionAnchor ω z)

/-- The one-hop anchor support gives the source boundary-gradient sum with
coefficient one. -/
theorem abs_sub_anchor_le_donorBoundaryGradientSum (u : Vertex d → ℝ) {x z : Vertex d}
    (hpath : DonorAnchorSupport ω m x z) :
    |u z - u (partitionAnchor ω z)| ≤ donorBoundaryGradientSum ω m u x := by
  obtain ⟨w, hw⟩ := hpath
  exact abs_sub_le_sum_gradNormIn_of_walk_support (openGraph ω) (Finset.filter_subset _ _) u w
    (fun y hy => Finset.mem_coe.1 (hw y hy))

/-- Cube vertices at sup-distance at most one are joined by a lattice walk
inside their unit neighborhood. -/
theorem exists_walk_donorUnitVertices {x z : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hz : z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hnear : ∀ i, |z i - x i| ≤ 1) :
    ∃ w : (nearestNeighborGraph d).Walk x z, ∀ y ∈ w.support, y ∈ donorUnitVertices m x := by
  let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  let lo : Vertex d := fun i => max (Q.corner i) (x i - 1)
  let hi : Vertex d := fun i => min (Q.corner i + Q.size) (x i + 2)
  have hrect (y : Vertex d) : y ∈ latticeRectangle lo hi ↔ y ∈ donorUnitVertices m x := by
    constructor
    · intro h
      apply Finset.mem_filter.2
      constructor
      · apply (IntegerCube.mem_vertices Q y).2
        intro i
        have h' := h i
        change max (Q.corner i) (x i - 1) ≤ y i ∧ y i < min (Q.corner i + Q.size) (x i + 2) at h'
        rw [max_le_iff, lt_min_iff] at h'
        omega
      · intro i
        have h' := h i
        change max (Q.corner i) (x i - 1) ≤ y i ∧ y i < min (Q.corner i + Q.size) (x i + 2) at h'
        rw [max_le_iff, lt_min_iff] at h'
        apply abs_le.2
        omega
    · intro h
      obtain ⟨hD, hnear'⟩ := Finset.mem_filter.1 h
      have hcoord := (IntegerCube.mem_vertices Q y).1 hD
      intro i
      have h' := abs_le.1 (hnear' i)
      have hD' := hcoord i
      change max (Q.corner i) (x i - 1) ≤ y i ∧ y i < min (Q.corner i + Q.size) (x i + 2)
      rw [max_le_iff, lt_min_iff]
      omega
  have hxN : x ∈ donorUnitVertices m x := Finset.mem_filter.2 ⟨hx, fun i => by simp⟩
  have hzN : z ∈ donorUnitVertices m x := Finset.mem_filter.2 ⟨hz, hnear⟩
  have hxR := (hrect x).2 hxN
  have hzR := (hrect z).2 hzN
  obtain ⟨W⟩ := reachable_allOpen_latticeRectangle lo hi hxR hzR
  have hle : openIn (allOpen d) (latticeRectangle lo hi) ≤ nearestNeighborGraph d := by
    intro a b hab
    simpa only [openGraph_allOpen] using hab.1
  refine ⟨W.mapLe hle, ?_⟩
  intro y hy
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hy
  exact (hrect y).1 (mem_of_mem_support_openIn_walk W hxR y hy)

/-- A sup-distance-one lattice oscillation is bounded by the unit-neighborhood
gradient sum with coefficient one. -/
theorem abs_sub_le_donorUnitGradientSum (f : Vertex d → ℝ) {x z : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hz : z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hnear : ∀ i, |z i - x i| ≤ 1) :
    |f z - f x| ≤ ∑ y ∈ donorUnitVertices m x,
      gradNormIn (nearestNeighborGraph d) (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices f y := by
  obtain ⟨w, hw⟩ := exists_walk_donorUnitVertices hx hz hnear
  have h := abs_sub_le_sum_gradNormIn_of_walk_support (nearestNeighborGraph d)
    (S := donorUnitVertices m x) (Finset.filter_subset _ _) f w hw
  rw [abs_sub_comm (f z) (f x)]
  exact h

/-- A boundary donor within one unit places the base point in the layer of
vertices at distance at most one from the lattice boundary. -/
theorem mem_cubeLayer_two_of_near_boundaryDonor {x z : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hz : z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hnear : ∀ i, |z i - x i| ≤ 1) (hb : z ∈ cubeClusterBoundary ω m) :
    x ∈ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube 2 := by
  let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  have hnot : z ∉ cubeInterior Q := (Finset.mem_filter.1 hb).2
  have hbad : ¬ ∀ i, Q.corner i + 1 ≤ z i ∧ z i + 2 ≤ Q.corner i + Q.size := by
    intro h
    exact hnot (Finset.mem_filter.2 ⟨hz, h⟩)
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  have hdist := abs_le.mp (hnear i)
  apply Finset.mem_filter.2
  refine ⟨hx, i, ?_⟩
  change x i < Q.corner i + 2 ∨ Q.corner i + Q.size ≤ x i + 2
  omega

/-- The source's coefficient-one lattice donor estimate, conditional only on
one-hop support for the boundary donor's anchor path. -/
theorem boundaryInterpolation_le_donorSums_of_support (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (⟨m, 0⟩ : TriadicCube d))
    (u : Vertex d → ℝ) {x z : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hz : z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hnear : ∀ i, |z i - x i| ≤ 1)
    (hpath : z ∈ cubeClusterBoundary ω m → DonorAnchorSupport ω m x z) :
    |boundaryInterpolation (partitionCoarseData hd hP ⟨m, 0⟩ hU)
        (cubeClusterBoundary ω m) u z -
      (partitionCoarseData hd hP ⟨m, 0⟩ hU).coarsen u x| ≤
    (∑ y ∈ donorUnitVertices m x,
      gradNormIn (nearestNeighborGraph d) (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices
        ((partitionCoarseData hd hP ⟨m, 0⟩ hU).coarsen u) y) +
      if x ∈ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube 2 then
        donorBoundaryGradientSum ω m u x else 0 := by
  have hcoarse := abs_sub_le_donorUnitGradientSum
    ((partitionCoarseData hd hP ⟨m, 0⟩ hU).coarsen u) hx hz hnear
  by_cases hb : z ∈ cubeClusterBoundary ω m
  · have hxlayer := mem_cubeLayer_two_of_near_boundaryDonor hx hz hnear hb
    have hcorrect := abs_sub_anchor_le_donorBoundaryGradientSum u (hpath hb)
    change |u z - (partitionCoarseData hd hP ⟨m, 0⟩ hU).coarsen u z| ≤ _ at hcorrect
    rw [boundaryInterpolation_of_mem _ u hb, if_pos hxlayer]
    linarith [abs_sub_le (u z) ((partitionCoarseData hd hP ⟨m, 0⟩ hU).coarsen u z)
      ((partitionCoarseData hd hP ⟨m, 0⟩ hU).coarsen u x)]
  · rw [boundaryInterpolation_of_not_mem _ u hb]
    by_cases hxlayer : x ∈ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube 2
    · rw [if_pos hxlayer]
      have hnonneg : 0 ≤ donorBoundaryGradientSum ω m u x :=
        Finset.sum_nonneg fun y _ => gradNormIn_nonneg _ _ _ _
      linarith
    · rw [if_neg hxlayer, add_zero]
      exact hcoarse

end Rigidity.Continuum
