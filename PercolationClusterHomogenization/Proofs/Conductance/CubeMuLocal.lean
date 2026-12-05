import PercolationClusterHomogenization.Proofs.Conductance.CubeLocal
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuLocality

/-!
# Transport, locality and translation covariance of the weighted cube formula `μ`

The weighted analogue of `Proofs/Cluster/GeneralMuLocality.lean`, following `CubeLocal.lean`. The
quantity `envCubeMu a U q` depends on the crossing cluster of `U`, on the conductances between its
vertices, on which of its vertices lie in the lattice interior of `U`, and on the coarse pairing,
which is conductance-free and reads the anchors of the partition cubes of the vertices of `U`.
A bijection of clusters respecting the conductances and the lattice interiors and carrying the
coarse pairing to the coarse pairing preserves `μ` (`envCubeMu_eq_of_equiv`). Hence:

* `envCubeMu a U q` is determined by the conductances of the pairs of vertices of `U` and the
  anchors of the partition cubes of the vertices of `U`
  (`envCubeMu_eq_of_edgeConductance_eq_of_anchor_eq`, `envCubeMu_eq_of_bond_eq_of_anchor_eq`);
* if the anchors of the partition cubes of the vertices of `V` move with a translation `c` by a
  multiple of the side of `V`, then `μ(V + c, q)` at the translated environment equals
  `μ(V, q)` (`envCubeMu_envTranslation`), in particular for a resolved cube whose partition cubes
  move with the translation (`envCubeMu_envTranslation_of_partition`).

The only change with respect to the unit statements is that the hypothesis on the open edges is
replaced by the equality of the conductances `edgeConductance`. The conductance-free locality of
goodness, anchors and the capped partition of the unit file is reused as it is.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

section Transport

variable {a a' : Environment d lam} {U U' : TriadicCube d}

/-- The weighted Dirichlet form is invariant under a bijection of clusters respecting the
conductances. -/
theorem envForm_comp_symm
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (u v : CubeFun (openEdges a) U) :
    envForm a' (crossingClusterVertices (openEdges a') U') (u ∘ e.symm) (v ∘ e.symm) =
      envForm a (crossingClusterVertices (openEdges a) U) u v := by
  rw [envForm_apply, envForm_apply]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hcond]

/-- Harmonicity is invariant under a bijection of clusters respecting the conductances and the
lattice interiors. -/
theorem comp_symm_mem_envCubeHarmonic_iff
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hint : ∀ x, U'.IsLatticeInterior (e x).1 ↔ U.IsLatticeInterior x.1)
    (u : CubeFun (openEdges a) U) :
    u ∘ e.symm ∈ envCubeHarmonic a' U' ↔ u ∈ envCubeHarmonic a U := by
  have hop : ∀ x, envOperatorAt a' (crossingClusterVertices (openEdges a') U') (e x)
      (u ∘ e.symm) = envOperatorAt a (crossingClusterVertices (openEdges a) U) x u := by
    intro x
    rw [envOperatorAt_apply, envOperatorAt_apply, ← e.sum_comp]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hcond]
  unfold envCubeHarmonic
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h x hx
    rw [← hop]
    exact h (e x) ((hint x).2 hx)
  · intro h y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hop]
    exact h x ((hint x).1 hy)

/-- **Relabelling invariance of `μ`.** A bijection of clusters which respects the conductances and
the lattice interiors and carries the coarse pairing to the coarse pairing preserves `μ`. -/
theorem envCubeMu_eq_of_equiv (q : Fin d → ℝ)
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hint : ∀ x, U'.IsLatticeInterior (e x).1 ↔ U.IsLatticeInterior x.1)
    (hvol : U'.latticeVolume = U.latticeVolume)
    (hcoarse : ∀ u : CubeFun (openEdges a) U,
      cubeCoarsePairing (openEdges a') U' q (u ∘ e.symm) =
        cubeCoarsePairing (openEdges a) U q u) :
    envCubeMu a' U' q = envCubeMu a U q := by
  let E : envCubeHarmonic a U ≃ envCubeHarmonic a' U' :=
    { toFun := fun w => ⟨w.1 ∘ e.symm, (comp_symm_mem_envCubeHarmonic_iff e hcond hint w.1).2 w.2⟩
      invFun := fun w => ⟨w.1 ∘ e, by
        apply (comp_symm_mem_envCubeHarmonic_iff e hcond hint (w.1 ∘ e)).1
        have : (w.1 ∘ e) ∘ e.symm = w.1 := by
          funext y
          simp only [Function.comp_apply, Equiv.apply_symm_apply]
        rw [this]
        exact w.2⟩
      left_inv := fun w => by
        ext y
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      right_inv := fun w => by
        ext y
        simp only [Function.comp_apply, Equiv.apply_symm_apply] }
  unfold envCubeMu
  symm
  refine Equiv.iInf_congr E fun w => ?_
  change (envForm a' (crossingClusterVertices (openEdges a') U') (w.1 ∘ e.symm) (w.1 ∘ e.symm) / 2 -
      cubeCoarsePairing (openEdges a') U' q (w.1 ∘ e.symm)) / U'.latticeVolume = _
  rw [envForm_comp_symm e hcond, hcoarse, hvol]

/-- **Locality of `μ`.** `μ(U, q)` is determined by the conductances `edgeConductance a x y` of the
pairs `x, y` of vertices of `U` and the anchors of the partition cubes of the vertices of `U`. -/
theorem envCubeMu_eq_of_edgeConductance_eq_of_anchor_eq
    (h : ∀ x ∈ U.vertices, ∀ y ∈ U.vertices, edgeConductance a x y = edgeConductance a' x y)
    (hanc : ∀ x ∈ U.vertices,
      partitionAnchor (openEdges a') x = partitionAnchor (openEdges a) x) (q : Fin d → ℝ) :
    envCubeMu a' U q = envCubeMu a U q := by
  have hadj : ∀ x ∈ U.vertices, ∀ y ∈ U.vertices,
      (openGraph (openEdges a)).Adj x y ↔ (openGraph (openEdges a')).Adj x y := by
    intro x hx y hy
    rw [openGraph_openEdges_adj_iff_pos, openGraph_openEdges_adj_iff_pos, h x hx y hy]
  have hC : ∀ x, x ∈ crossingClusterVertices (openEdges a) U ↔
      x ∈ crossingClusterVertices (openEdges a') U := by
    intro x
    rw [mem_crossingClusterVertices, mem_crossingClusterVertices,
      TriadicCube.crossingCluster_eq_of_adj_iff hadj]
  let e : ↥(crossingClusterVertices (openEdges a) U) ≃
      ↥(crossingClusterVertices (openEdges a') U) := Equiv.subtypeEquivRight hC
  have hext : ∀ (u : CubeFun (openEdges a) U) (y : Vertex d),
      cubeExtend (openEdges a') U (u ∘ e.symm) y = cubeExtend (openEdges a) U u y := by
    intro u y
    by_cases hy : y ∈ crossingClusterVertices (openEdges a) U
    · rw [cubeExtend_apply_of_mem _ ((hC y).1 hy), cubeExtend_apply_of_mem _ hy]
      rfl
    · have hy' : y ∉ crossingClusterVertices (openEdges a') U := fun h' => hy ((hC y).2 h')
      change (if h : y ∈ crossingClusterVertices (openEdges a') U then (u ∘ e.symm) ⟨y, h⟩
          else 0) = if h : y ∈ crossingClusterVertices (openEdges a) U then u ⟨y, h⟩ else 0
      rw [dif_neg hy', dif_neg hy]
  refine envCubeMu_eq_of_equiv q e (fun x y => ?_) (fun x => Iff.rfl) rfl fun u => ?_
  · exact (h x.1 (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 x.2)) y.1
      (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 y.2))).symm
  · rw [cubeCoarsePairing_apply, cubeCoarsePairing_apply]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [hanc _ ((U.mem_toIntegerCube_vertices _).1 hi),
        hanc _ ((U.mem_toIntegerCube_vertices _).1 hx), hext, hext]
    · rfl

/-- **Locality of `μ`.** `μ(U, q)` is determined by the conductances of the bonds with both
endpoints in `U` and the anchors of the partition cubes of the vertices of `U`. -/
theorem envCubeMu_eq_of_bond_eq_of_anchor_eq
    (h : ∀ e : Bond d, (∀ z ∈ e.val, z ∈ U.vertices) → a e = a' e)
    (hanc : ∀ x ∈ U.vertices,
      partitionAnchor (openEdges a') x = partitionAnchor (openEdges a) x) (q : Fin d → ℝ) :
    envCubeMu a' U q = envCubeMu a U q := by
  classical
  refine envCubeMu_eq_of_edgeConductance_eq_of_anchor_eq (fun x hx y hy => ?_) hanc q
  unfold edgeConductance
  by_cases hxy : (nearestNeighborGraph d).Adj x y
  · rw [dif_pos hxy, dif_pos hxy, h (bondOfAdjacent hxy)]
    intro z hz
    change z ∈ s(x, y) at hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hx
    · exact hy
  · rw [dif_neg hxy, dif_neg hxy]

end Transport

section Translation

variable {V : TriadicCube d} {c : Vertex d}

/-- The coarse pairing is carried to the coarse pairing by a bijection of the clusters of a cube
and of its translate, when the anchors move with the translation. -/
theorem cubeCoarsePairing_comp_symm_translation {ω ω' : Configuration d}
    (hc : ∀ i, V.side ∣ c i)
    (e : ↥(crossingClusterVertices ω V) ≃ ↥(crossingClusterVertices ω' (V.shift c)))
    (he : ∀ x, (e x).1 = x.1 + c)
    (hanc : ∀ x ∈ V.vertices, partitionAnchor ω' (x + c) = partitionAnchor ω x + c)
    (q : Fin d → ℝ) (u : CubeFun ω V) :
    cubeCoarsePairing ω' (V.shift c) q (u ∘ e.symm) = cubeCoarsePairing ω V q u := by
  have hC : ∀ y, y + c ∈ crossingClusterVertices ω' (V.shift c) ↔
      y ∈ crossingClusterVertices ω V := fun y => by
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y + c, hy⟩
      have : x.1 + c = y + c := by rw [← he x, hx]
      rw [← add_right_cancel this]
      exact x.2
    · intro hy
      have := (e ⟨y, hy⟩).2
      rwa [he] at this
  have hext : ∀ y : Vertex d,
      cubeExtend ω' (V.shift c) (u ∘ e.symm) (y + c) = cubeExtend ω V u y := by
    intro y
    by_cases hy : y ∈ crossingClusterVertices ω V
    · have hy' := (hC y).2 hy
      rw [cubeExtend_apply_of_mem _ hy', cubeExtend_apply_of_mem _ hy]
      change u (e.symm ⟨y + c, hy'⟩) = u ⟨y, hy⟩
      congr 1
      exact (Equiv.symm_apply_eq e).2 (Subtype.ext (he ⟨y, hy⟩).symm)
    · have hy' : y + c ∉ crossingClusterVertices ω' (V.shift c) := fun h => hy ((hC y).1 h)
      change (if h : y + c ∈ crossingClusterVertices ω' (V.shift c)
          then (u ∘ e.symm) ⟨y + c, h⟩ else 0) =
        if h : y ∈ crossingClusterVertices ω V then u ⟨y, h⟩ else 0
      rw [dif_neg hy', dif_neg hy]
  rw [cubeCoarsePairing_apply, cubeCoarsePairing_apply,
    TriadicCube.sum_shift_toIntegerCube_vertices hc]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
  have hxV : x ∈ V.vertices := (V.mem_toIntegerCube_vertices x).1 hx
  have hswap : x + c + LatticeProb.unit i = x + LatticeProb.unit i + c := by abel
  have hmem : x + c + LatticeProb.unit i ∈ (V.shift c).toIntegerCube.vertices ↔
      x + LatticeProb.unit i ∈ V.toIntegerCube.vertices := by
    rw [TriadicCube.mem_toIntegerCube_vertices, TriadicCube.mem_toIntegerCube_vertices, hswap]
    exact TriadicCube.add_mem_shift_iff hc _
  by_cases hi : x + LatticeProb.unit i ∈ V.toIntegerCube.vertices
  · rw [if_pos (hmem.2 hi), if_pos hi, hswap,
      hanc _ ((V.mem_toIntegerCube_vertices _).1 hi), hanc x hxV, hext, hext]
  · rw [if_neg fun h => hi (hmem.1 h), if_neg hi]

/-- **Translation covariance of `μ`.** If the anchors of the partition cubes of the vertices of `V`
move with a translation `c` by a multiple of the side of `V`, then `μ(V + c, q)` at the translated
environment equals `μ(V, q)`. -/
theorem envCubeMu_envTranslation (a : Environment d lam) (hc : ∀ i, V.side ∣ c i)
    (hanc : ∀ x ∈ V.vertices,
      partitionAnchor (configurationTranslation c (openEdges a)) (x + c) =
        partitionAnchor (openEdges a) x + c)
    (q : Fin d → ℝ) :
    envCubeMu (envTranslation c a) (V.shift c) q = envCubeMu a V q := by
  have hO := openEdges_envTranslation c a
  let e : ↥(crossingClusterVertices (openEdges a) V) ≃
      ↥(crossingClusterVertices (openEdges (envTranslation c a)) (V.shift c)) :=
    (crossingClusterVerticesShiftEquiv (openEdges a) hc).trans
      (Equiv.subtypeEquivRight fun y => by rw [hO])
  have he : ∀ x, (e x).1 = x.1 + c := fun x => rfl
  refine envCubeMu_eq_of_equiv q e (fun x y => ?_) (fun x => ?_) rfl fun u => ?_
  · rw [he, he]
    exact edgeConductance_envTranslation_add c a x.1 y.1
  · rw [he]
    exact TriadicCube.isLatticeInterior_shift_iff hc x.1
  · exact cubeCoarsePairing_comp_symm_translation hc e he (by rw [hO]; exact hanc) q u

/-- **Translation covariance of `μ` on resolved cubes.** If the partition cubes of the vertices of
a resolved cube `V` move with a translation by a multiple of the side of `V`, so does `μ`. The
partition, the anchors and the resolution are functions of the occupied edges of the environment. -/
theorem envCubeMu_envTranslation_of_partition (a : Environment d lam)
    (hres : PartitionResolved (openEdges a) V) (hc : ∀ i, V.side ∣ c i)
    (hpart : ∀ x ∈ V.vertices,
      partitionCube (configurationTranslation c (openEdges a)) (x + c) =
        (partitionCube (openEdges a) x).shift c)
    (q : Fin d → ℝ) :
    envCubeMu (envTranslation c a) (V.shift c) q = envCubeMu a V q :=
  envCubeMu_envTranslation a hc (fun x hx => partitionAnchor_translation (hpart x hx)
    fun i => (pow_dvd_pow 3 (hres x hx)).trans (hc i)) q

end Translation

end Rigidity.Conductance
