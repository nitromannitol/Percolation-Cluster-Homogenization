import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersTail
import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersLocal

/-!
# Local measurability of the centered finite Meyers event

The finite estimate depends only on the induced open graph in the translated
threefold enlargement of the centered triple.
-/

namespace Rigidity.Proofs.Cluster

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical

variable {d : ℕ}

private theorem finite_meyers_estimate_of_adj_iff {ω ω' : Configuration d}
    {U U' B B' : Finset (Vertex d)} (hU : U = U') (hB : B = B') (hBU : B ⊆ U)
    (h : ∀ x ∈ U, ∀ z, (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z)
    (ε K a b : ℝ)
    (hest : ∀ u : FiniteClusterFun U, u ∈ finiteClusterHarmonicOn ω U (openInterior ω U) →
      let g := gradNormIn (openGraph ω) U (fun x => finiteClusterEval U x u)
      ((∑ z ∈ B, g z ^ (2 + ε)) / a) ^ (1 / (2 + ε)) ≤
        K * ((∑ z ∈ U, g z ^ 2) / b) ^ (1 / 2 : ℝ)) :
    ∀ u : FiniteClusterFun U', u ∈ finiteClusterHarmonicOn ω' U' (openInterior ω' U') →
      let g := gradNormIn (openGraph ω') U' (fun x => finiteClusterEval U' x u)
      ((∑ z ∈ B', g z ^ (2 + ε)) / a) ^ (1 / (2 + ε)) ≤
        K * ((∑ z ∈ U', g z ^ 2) / b) ^ (1 / 2 : ℝ) := by
  subst U'
  subst B'
  intro u hu
  have hu' := (finiteClusterHarmonicOn_openInterior_iff_of_adj_iff U h u).2 hu
  have hg : ∀ z ∈ U, gradNormIn (openGraph ω) U (fun x => finiteClusterEval U x u) z =
      gradNormIn (openGraph ω') U (fun x => finiteClusterEval U x u) z := by
    intro z hz
    exact gradNormIn_eq_of_adj_iff U (h z hz) _
  have h1 : (∑ z ∈ B, gradNormIn (openGraph ω) U (fun x => finiteClusterEval U x u) z ^ (2 + ε)) =
      ∑ z ∈ B, gradNormIn (openGraph ω') U (fun x => finiteClusterEval U x u) z ^ (2 + ε) := by
    exact Finset.sum_congr rfl fun z hz => by rw [hg z (hBU hz)]
  have h2 : (∑ z ∈ U, gradNormIn (openGraph ω) U (fun x => finiteClusterEval U x u) z ^ 2) =
      ∑ z ∈ U, gradNormIn (openGraph ω') U (fun x => finiteClusterEval U x u) z ^ 2 := by
    exact Finset.sum_congr rfl fun z hz => by rw [hg z hz]
  simpa only [h1, h2] using hest u hu'

private theorem centeredFiniteMeyers_of_agree (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    {ω ω' : Configuration d} (ε K : ℝ) (y : Vertex d)
    (h : ∀ x ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
      ∀ z ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
        (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z)
    (hM : centeredFiniteMeyers ε K ω k y) : centeredFiniteMeyers ε K ω' k y := by
  obtain ⟨hg, r, hr, hne, hsub, hreach, hest⟩ := hM
  have hg' : centeredTripleGood ω' k y := (centeredTripleGood_congr k y
    (fun x hx z hz => h _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩)).1 hg
  obtain ⟨r', hr'⟩ := CenteredTripleGood.exists_root hg'
  have hG := centeredTriple_openIn_eq_of_agree h
  have hB := base_crossingClusterVertices_eq_of_openIn_eq hG
  have hU := centeredTripleComponent_eq_of_roots hd hk hg hr hr' hG
  have ha : ∀ x ∈ centeredTripleComponent ω k y (r + center k y), ∀ z,
      (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z := by
    intro x hx z
    exact centeredTriple_adj_iff_of_agree h
      (mem_enlSquare_vertices.mpr (centeredTripleComponent_subset ω k y _ hx)) z
  refine ⟨hg', r', hr', ?_, ?_, ?_, ?_⟩
  · rwa [← hB]
  · rwa [← hB, ← hU]
  · intro x hx
    have hx' : x ∈ crossingClusterVertices ω ⟨k, idx k y⟩ := by rwa [hB]
    rw [← hU, ← hG]
    exact hreach x hx'
  · exact finite_meyers_estimate_of_adj_iff hU hB hsub ha ε K _ _ hest

/-- The centered finite Meyers test is determined by the translated enlarged graph. -/
theorem centeredFiniteMeyers_congr (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    {ω ω' : Configuration d} (ε K : ℝ) (y : Vertex d)
    (h : ∀ x ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
      ∀ z ∈ (fun x : Vertex d => x + center k y) ''
        (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
        (openGraph ω).Adj x z ↔ (openGraph ω').Adj x z) :
    centeredFiniteMeyers ε K ω k y ↔ centeredFiniteMeyers ε K ω' k y :=
  ⟨centeredFiniteMeyers_of_agree hd hk ε K y h,
    centeredFiniteMeyers_of_agree hd hk ε K y (fun x hx z hz => (h x hx z hz).symm)⟩

/-- The centered finite Meyers event is measurable in the local edge sigma-algebra. -/
theorem measurableSet_centeredFiniteMeyers_local (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    (ε K : ℝ) (y : Vertex d) :
    MeasurableSet[localEdgeSigma ((fun x : Vertex d => x + center k y) ''
      (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple)]
      {ω : Configuration d | centeredFiniteMeyers ε K ω k y} := by
  let U := (fun x : Vertex d => x + center k y) ''
    (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple
  have hU : U.Finite := (TriadicCube.finite_centeredTriple _).image _
  refine localGraphSigma_le_localEdgeSigma U hU _ ?_
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨{g | ∃ ω' : Configuration d, (openGraph ω').induce U = g ∧
    centeredFiniteMeyers ε K ω' k y}, MeasurableSpace.measurableSet_top, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ω', hind, hω'⟩
    apply (centeredFiniteMeyers_congr hd hk ε K y ?_).mp hω'
    intro x hx z hz
    have h := congrArg (fun g : SimpleGraph U => g.Adj ⟨x, hx⟩ ⟨z, hz⟩) hind
    simpa using h
  · intro hω
    exact ⟨ω, rfl, hω⟩

/-- The centered finite Meyers event is measurable in the configuration sigma-algebra. -/
theorem measurableSet_centeredFiniteMeyers (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    (ε K : ℝ) (y : Vertex d) :
    MeasurableSet {ω : Configuration d | centeredFiniteMeyers ε K ω k y} := by
  apply (show localEdgeSigma ((fun x : Vertex d => x + center k y) ''
      (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple) ≤
      (inferInstance : MeasurableSpace (Configuration d)) from ?_) _
      (measurableSet_centeredFiniteMeyers_local hd hk ε K y)
  refine MeasurableSpace.generateFrom_le fun E hE => ?_
  obtain ⟨x, _, z, _, rfl⟩ := hE
  exact measurableSet_openGraph_adj x z

end Rigidity.Proofs.Cluster
