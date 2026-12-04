import PercolationClusterHomogenization.Proofs.Cluster.CenteredMeyersBridge

/-!
# Identification of the centered component

The central child's well-connectedness provides a vertex in its crossing cluster.
At positive base scale, every such vertex determines the same open component of the
centered triple as a well-connected root of the translated triple.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ}

/-- Child well-connectedness gives a vertex of the base crossing cluster. -/
theorem CenteredTripleGood.base_crossingClusterVertices_nonempty
    {ω : Configuration d} {k : ℕ} {y : Vertex d}
    (hgood : centeredTripleGood ω k y) :
    (crossingClusterVertices ω ⟨k, idx k y⟩).Nonempty := by
  have hc := ((centeredTripleGood_iff ω k y).1 hgood).2 (fun _ => 1)
  have hc' := (origin_child_wellConnectedIn_translation_iff ω k y (fun _ => 1)).2 hc
  rw [origin_center_child_shift] at hc'
  obtain ⟨r, hr⟩ := ((⟨k, idx k y⟩ : TriadicCube d).wellConnectedIn_threeQuarter_iff ω).1 hc'
  exact ⟨r, mem_crossingClusterVertices.mpr hr.mem_crossingCluster⟩

/-- Any vertex in the component determines its entire restricted reachable set. -/
theorem centeredTripleComponent_eq_reachable {ω : Configuration d} {k : ℕ}
    {y r x : Vertex d} (hx : x ∈ centeredTripleComponent ω k y r) :
    (↑(centeredTripleComponent ω k y r) : Set (Vertex d)) =
      {z | (openIn ω (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable x z} := by
  have hxbox := (mem_centeredTripleComponent.mp hx).1
  have hrx := (mem_centeredTripleComponent.mp hx).2
  ext z
  constructor
  · intro hz
    exact hrx.symm.trans (mem_centeredTripleComponent.mp hz).2
  · intro hxz
    apply mem_centeredTripleComponent.mpr
    refine ⟨mem_enlSquare_vertices.mp (mem_of_reachable_openIn_of_mem
      (mem_enlSquare_vertices.mpr hxbox) hxz), hrx.trans hxz⟩

/-- Every base crossing vertex determines the centered triple's open component. -/
theorem centeredTripleComponent_eq_reachable_of_mem_base_crossingCluster (hd : 0 < d)
    {ω : Configuration d} {k : ℕ} (hk : 1 ≤ k) (y r x : Vertex d)
    (hroot : (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω) r)
    (hx : x ∈ crossingClusterVertices ω ⟨k, idx k y⟩) :
    (↑(centeredTripleComponent ω k y (r + center k y)) : Set (Vertex d)) =
      {z | (openIn ω (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable x z} :=
  centeredTripleComponent_eq_reachable
    (crossingClusterVertices_subset_centeredTripleComponent hd hk y r hroot hx)

end Rigidity.Proofs.Cluster
