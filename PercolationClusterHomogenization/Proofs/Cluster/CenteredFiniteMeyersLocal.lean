import PercolationClusterHomogenization.Proofs.Cluster.CenteredComponentIdentification
import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterMeyersBridge
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHLocal

/-!
# Locality of centered finite components

The translated threefold enlargement contains the centered triple and its lattice
neighbors, so its induced open graph determines the restricted graph and finite
components in the triple.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical

variable {d : ℕ}

/-- A lattice neighbor of the centered triple belongs to its translated enlargement. -/
theorem mem_translated_centeredTriple_of_near {k : ℕ} {y z w : Vertex d}
    (hz : z ∈ (enlSquare k y).vertices) (hw : ∀ i, |w i - z i| ≤ 1) :
    w ∈ (fun x : Vertex d => x + center k y) ''
      (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple := by
  refine ⟨w - center k y, ?_, sub_add_cancel _ _⟩
  intro i
  have h := (mem_enlSquare_vertices.mp hz)
  rw [enl, mem_box] at h
  have hi := h i
  have hwi := hw i
  have hh := two_mul_halfSide_add_one (k + 1)
  have hp : (0 : ℤ) < 3 ^ (k + 1) := by positivity
  change |2 * ((w i - center k y i) - 0)| < 3 * (3 : ℤ) ^ (k + 1)
  rw [abs_le] at hi hwi
  rw [abs_lt]
  constructor <;> nlinarith [hi.1, hi.2, hwi.1, hwi.2]

/-- The centered triple lies in its translated threefold enlargement. -/
theorem enlSquare_subset_translated_centeredTriple (k : ℕ) (y : Vertex d) :
    (↑(enlSquare k y).vertices : Set (Vertex d)) ⊆
      (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple := by
  intro z hz
  exact mem_translated_centeredTriple_of_near hz (fun i => by simp)

/-- Agreement in the translated enlargement determines every edge at a triple vertex. -/
theorem centeredTriple_adj_iff_of_agree {ω ω' : Configuration d} {k : ℕ} {y : Vertex d}
    (h : ∀ x ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
      ∀ z ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
        (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z)
    {z : Vertex d} (hz : z ∈ (enlSquare k y).vertices) (w : Vertex d) :
    (openGraph ω).Adj z w ↔ (openGraph ω').Adj z w :=
  GeneralDim.adj_iff_of_near h (fun _ hw => mem_translated_centeredTriple_of_near hz hw) w

/-- The restricted open graph of the centered triple is locally determined. -/
theorem centeredTriple_openIn_eq_of_agree {ω ω' : Configuration d} {k : ℕ} {y : Vertex d}
    (h : ∀ x ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
      ∀ z ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
        (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z) :
    openIn ω (↑(enlSquare k y).vertices : Set (Vertex d)) =
      openIn ω' (↑(enlSquare k y).vertices : Set (Vertex d)) :=
  openIn_eq_of_agree_on (enlSquare_subset_translated_centeredTriple k y) h

/-- A component with the same root is determined by the restricted open graph. -/
theorem centeredTripleComponent_eq_of_openIn_eq {ω ω' : Configuration d} {k : ℕ}
    {y r : Vertex d}
    (h : openIn ω (↑(enlSquare k y).vertices : Set (Vertex d)) =
      openIn ω' (↑(enlSquare k y).vertices : Set (Vertex d))) :
    centeredTripleComponent ω k y r = centeredTripleComponent ω' k y r := by
  ext z
  simp only [mem_centeredTripleComponent, h]

/-- The base crossing cluster is determined by edges in the centered triple. -/
theorem base_crossingClusterVertices_eq_of_openIn_eq {ω ω' : Configuration d} {k : ℕ}
    {y : Vertex d}
    (h : openIn ω (↑(enlSquare k y).vertices : Set (Vertex d)) =
      openIn ω' (↑(enlSquare k y).vertices : Set (Vertex d))) :
    crossingClusterVertices ω ⟨k, idx k y⟩ = crossingClusterVertices ω' ⟨k, idx k y⟩ := by
  apply Finset.ext
  intro x
  rw [mem_crossingClusterVertices, mem_crossingClusterVertices]
  apply Set.ext_iff.mp (TriadicCube.crossingCluster_eq_of_adj_iff (U := ⟨k, idx k y⟩) ?_) x
  intro a ha b hb
  have ha' : a ∈ (enlSquare k y).vertices :=
    mem_enlSquare_vertices.mpr (cube_subset_enl 1 k y (mem_triadicCube_idx_iff.mp ha))
  have hb' : b ∈ (enlSquare k y).vertices :=
    mem_enlSquare_vertices.mpr (cube_subset_enl 1 k y (mem_triadicCube_idx_iff.mp hb))
  have he := congrArg (fun G : SimpleGraph (Vertex d) => G.Adj a b) h
  have he' := iff_of_eq he
  change ((openGraph ω).Adj a b ∧ a ∈ (enlSquare k y).vertices ∧
      b ∈ (enlSquare k y).vertices) ↔
    ((openGraph ω').Adj a b ∧ a ∈ (enlSquare k y).vertices ∧
      b ∈ (enlSquare k y).vertices) at he'
  simpa only [ha', hb', and_true] using he'

/-- Roots from two good configurations give the same component if their restricted graphs agree. -/
theorem centeredTripleComponent_eq_of_roots (hd : 0 < d) {ω ω' : Configuration d}
    {k : ℕ} (hk : 1 ≤ k) {y r r' : Vertex d}
    (hgood : centeredTripleGood ω k y)
    (hr : (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω) r)
    (hr' : (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω') r')
    (h : openIn ω (↑(enlSquare k y).vertices : Set (Vertex d)) =
      openIn ω' (↑(enlSquare k y).vertices : Set (Vertex d))) :
    centeredTripleComponent ω k y (r + center k y) =
      centeredTripleComponent ω' k y (r' + center k y) := by
  obtain ⟨x, hx⟩ := CenteredTripleGood.base_crossingClusterVertices_nonempty hgood
  have hx' : x ∈ crossingClusterVertices ω' ⟨k, idx k y⟩ := by
    rwa [← base_crossingClusterVertices_eq_of_openIn_eq h]
  apply Finset.coe_injective
  calc
    (↑(centeredTripleComponent ω k y (r + center k y)) : Set (Vertex d)) =
        {z | (openIn ω (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable x z} :=
      centeredTripleComponent_eq_reachable_of_mem_base_crossingCluster hd hk y r x hr hx
    _ = {z | (openIn ω' (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable x z} := by rw [h]
    _ = (↑(centeredTripleComponent ω' k y (r' + center k y)) : Set (Vertex d)) :=
      (centeredTripleComponent_eq_reachable_of_mem_base_crossingCluster hd hk y r' x hr' hx').symm

/-- Agreement of all incident edges on a finite set preserves its open interior. -/
theorem openInterior_eq_of_adj_iff {ω ω' : Configuration d} (U : Finset (Vertex d))
    (h : ∀ x ∈ U, ∀ z, (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z) :
    openInterior ω U = openInterior ω' U := by
  ext x
  simp only [openInterior, Set.mem_setOf_eq]
  constructor <;> rintro ⟨hx, hi⟩ <;> refine ⟨hx, fun z hz => ?_⟩
  · exact hi z ((h x hx z).mpr hz)
  · exact hi z ((h x hx z).mp hz)

/-- Agreement of incident edges preserves finite-cluster harmonicity. -/
theorem finiteClusterHarmonicOn_openInterior_iff_of_adj_iff {ω ω' : Configuration d}
    (U : Finset (Vertex d))
    (h : ∀ x ∈ U, ∀ z, (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z)
    (u : FiniteClusterFun U) :
    u ∈ finiteClusterHarmonicOn ω U (openInterior ω U) ↔
      u ∈ finiteClusterHarmonicOn ω' U (openInterior ω' U) := by
  have hL : ∀ x : ↥U, finiteClusterLaplacianAt ω U x u =
      finiteClusterLaplacianAt ω' U x u := by
    intro x
    rw [finiteClusterLaplacianAt_apply, finiteClusterLaplacianAt_apply]
    apply Finset.sum_congr rfl
    intro z hz
    rw [h x x.property z]
  rw [mem_finiteClusterHarmonicOn, mem_finiteClusterHarmonicOn,
    openInterior_eq_of_adj_iff U h]
  simp only [hL]

/-- Agreement of incident edges preserves each finite gradient magnitude. -/
theorem gradNormIn_eq_of_adj_iff {ω ω' : Configuration d} (U : Finset (Vertex d))
    {x : Vertex d}
    (h : ∀ z, (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z)
    (u : Vertex d → ℝ) :
    gradNormIn (openGraph ω) U u x = gradNormIn (openGraph ω') U u x := by
  unfold gradNormIn
  congr 2
  apply Finset.sum_congr rfl
  intro z hz
  rw [h z]

end Rigidity.Proofs.Cluster
