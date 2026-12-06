import PercolationClusterHomogenization.Proofs.Conductance.FieldPairingEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMeasurable

/-!
# Locality and measurability of the weighted `μ` against a field

The weighted version of the second half of `Proofs/Cluster/GeneralFieldPairing.lean`
(`cubeFluxPairing_comp_symm`, `cubeMuGen_eq_of_equiv`, `cubeMuGen_eq_of_adj_iff_of_anchor_eq`,
`measurable_cubeMuGen_indicator`), following `CubeMuLocal.lean` and `Measurability.lean`.

* **Transport** (`envFlux_comp_symm`, `envCubeMuGen_eq_of_equiv`). A bijection of clusters
  respecting the conductances, their displacements and the lattice interiors, and carrying the
  field pairing to the field pairing, preserves `μ_{g,p}`.
* **Locality** (`envCubeMuGen_eq_of_edgeConductance_eq_of_anchor_eq`,
  `envCubeMuGen_eq_of_bond_eq_of_anchor_eq`). `μ_{g,p}(U)` is determined by the conductances of the
  pairs of vertices of `U` and the anchors of the partition cubes of the vertices of `U`. As for
  `envCubeMu_eq_of_edgeConductance_eq_of_anchor_eq`, the hypothesis on the open edges of the unit
  statement is replaced by the equality of the conductances.
* **Measurability** (`measurable_envCubeMuGen_indicator`). On the partition event and for a
  resolved cube, `μ_{g,p}(V)` is given by the dual formula of `exists_isGreatest_eq_iInf_iSup`
  (`envCubeMuGen_eq_neg_iInf_iSup`) with the functional `ℓ_g + F_p`, and the discrete data (the
  cluster and the anchors of the partition cubes of the vertices of `V`) take countably many
  values, each on a measurable set of environments. The measurability is stated without
  `NeZero d`, as in the unit statement.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

section Transport

variable {a a' : Environment d lam} {U U' : TriadicCube d}

/-- The weighted flux pairing is invariant under a bijection of clusters respecting the
conductances and the displacements of the vertices (`cubeFluxPairing_comp_symm`). -/
theorem envFlux_comp_symm
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hdisp : ∀ x y i, ((e y).1 i : ℝ) - (e x).1 i = (y.1 i : ℝ) - x.1 i)
    (p : Fin d → ℝ) (u : CubeFun (openEdges a) U) :
    envFlux a' (crossingClusterVertices (openEdges a') U') p (u ∘ e.symm) =
      envFlux a (crossingClusterVertices (openEdges a) U) p u := by
  rw [envFlux_apply, envFlux_apply]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hcond, hdisp]

/-- **Relabelling invariance of `μ_{g,p}`** (`cubeMuGen_eq_of_equiv`). A bijection of clusters which
respects the conductances, their displacements and the lattice interiors and carries the field
pairing to the field pairing preserves `μ_{g,p}`. -/
theorem envCubeMuGen_eq_of_equiv (g : Vertex d → Fin d → ℝ) (p : Fin d → ℝ)
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hdisp : ∀ x y i, ((e y).1 i : ℝ) - (e x).1 i = (y.1 i : ℝ) - x.1 i)
    (hint : ∀ x, U'.IsLatticeInterior (e x).1 ↔ U.IsLatticeInterior x.1)
    (hvol : U'.latticeVolume = U.latticeVolume)
    (hfield : ∀ u : CubeFun (openEdges a) U,
      cubeFieldPairing (openEdges a') U' g (u ∘ e.symm) = cubeFieldPairing (openEdges a) U g u) :
    envCubeMuGen a' U' g p = envCubeMuGen a U g p := by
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
  unfold envCubeMuGen
  symm
  refine Equiv.iInf_congr E fun w => ?_
  change (envForm a' (crossingClusterVertices (openEdges a') U') (w.1 ∘ e.symm) (w.1 ∘ e.symm) / 2 -
      (cubeFieldPairing (openEdges a') U' g (w.1 ∘ e.symm) +
        envFlux a' (crossingClusterVertices (openEdges a') U') p (w.1 ∘ e.symm))) /
          U'.latticeVolume = _
  rw [envForm_comp_symm e hcond, hfield, envFlux_comp_symm e hcond hdisp, hvol]

/-- **Locality of `μ_{g,p}`.** `μ_{g,p}(U)` is determined by the conductances
`edgeConductance a x y` of the pairs `x, y` of vertices of `U` and the anchors of the partition
cubes of the vertices of `U`. -/
theorem envCubeMuGen_eq_of_edgeConductance_eq_of_anchor_eq
    (h : ∀ x ∈ U.vertices, ∀ y ∈ U.vertices, edgeConductance a x y = edgeConductance a' x y)
    (hanc : ∀ x ∈ U.vertices,
      partitionAnchor (openEdges a') x = partitionAnchor (openEdges a) x)
    (g : Vertex d → Fin d → ℝ) (p : Fin d → ℝ) :
    envCubeMuGen a' U g p = envCubeMuGen a U g p := by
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
  refine envCubeMuGen_eq_of_equiv g p e (fun x y => ?_) (fun x y i => rfl) (fun x => Iff.rfl) rfl
    fun u => ?_
  · exact (h x.1 (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 x.2)) y.1
      (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 y.2))).symm
  · rw [cubeFieldPairing_apply, cubeFieldPairing_apply]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [hanc _ ((U.mem_toIntegerCube_vertices _).1 hi),
        hanc _ ((U.mem_toIntegerCube_vertices _).1 hx), hext, hext]
    · rfl

/-- **Locality of `μ_{g,p}`.** `μ_{g,p}(U)` is determined by the conductances of the bonds with
both endpoints in `U` and the anchors of the partition cubes of the vertices of `U`. -/
theorem envCubeMuGen_eq_of_bond_eq_of_anchor_eq
    (h : ∀ e : Bond d, (∀ z ∈ e.val, z ∈ U.vertices) → a e = a' e)
    (hanc : ∀ x ∈ U.vertices,
      partitionAnchor (openEdges a') x = partitionAnchor (openEdges a) x)
    (g : Vertex d → Fin d → ℝ) (p : Fin d → ℝ) :
    envCubeMuGen a' U g p = envCubeMuGen a U g p := by
  refine envCubeMuGen_eq_of_edgeConductance_eq_of_anchor_eq (fun x hx y hy => ?_) hanc g p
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

section Measurable

/-- Evaluation of a function on the cluster at a vertex, as the extension by zero. -/
theorem finiteClusterEval_cluster_eq {ω : Configuration d} {U : TriadicCube d}
    (u : CubeFun ω U) (y : Vertex d) :
    finiteClusterEval (crossingClusterVertices ω U) y u = cubeExtend ω U u y := by
  by_cases hy : y ∈ crossingClusterVertices ω U
  · rw [finiteClusterEval_apply_of_mem u hy, cubeExtend_apply_of_mem u hy]
  · change _ = if h : y ∈ crossingClusterVertices ω U then u ⟨y, h⟩ else 0
    rw [dif_neg hy]
    simp [finiteClusterEval, hy]

/-- The functional on functions on `S` given by the field `g` and the anchor values `anc` at the
vertices of `V`: on the partition event, with `S` the crossing cluster of `V` and `anc` the anchors
of the partition cubes, it is `cubeFieldPairing`. -/
noncomputable def fieldPairingOfAnchors (V : TriadicCube d) (S : Finset (Vertex d))
    (anc : ↥V.toIntegerCube.vertices → Vertex d) (g : Vertex d → Fin d → ℝ) :
    Module.Dual ℝ (FiniteClusterFun S) :=
  ∑ x : ↥V.toIntegerCube.vertices, ∑ i : Fin d,
    if h : x.1 + LatticeProb.unit i ∈ V.toIntegerCube.vertices then
      g x.1 i • (finiteClusterEval S (anc ⟨x.1 + LatticeProb.unit i, h⟩) -
        finiteClusterEval S (anc x))
    else 0

/-- The pairing through the partition anchors is the cube field pairing. -/
theorem fieldPairingOfAnchors_eq (a : Environment d lam) (V : TriadicCube d)
    (g : Vertex d → Fin d → ℝ) :
    fieldPairingOfAnchors V (crossingClusterVertices (openEdges a) V)
        (fun x => partitionAnchor (openEdges a) x.1) g = cubeFieldPairing (openEdges a) V g := by
  refine LinearMap.ext fun u => ?_
  rw [cubeFieldPairing_apply, fieldPairingOfAnchors]
  simp only [LinearMap.sum_apply]
  rw [← Finset.sum_coe_sort V.toIntegerCube.vertices]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x.1 + LatticeProb.unit i ∈ V.toIntegerCube.vertices
  · rw [dif_pos h, if_pos h]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      finiteClusterEval_cluster_eq]
  · rw [dif_neg h, if_neg h]
    rfl

/-- On the partition event and for a resolved cube, `μ_{g,p}(V)` by the dual formula. -/
theorem envCubeMuGen_eq_neg_iInf_iSup {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {V : TriadicCube d}
    (hV : PartitionResolved (openEdges a) V) (g : Vertex d → Fin d → ℝ) (p : Fin d → ℝ) :
    envCubeMuGen a V g p =
      -(⨅ l : ↥(crossingClusterVertices (openEdges a) V) → ℚ,
        ⨆ r : ↥(crossingClusterVertices (openEdges a) V) → ℚ,
          dualObjective a (crossingClusterVertices (openEdges a) V) {x | V.IsLatticeInterior x}
            (cubeFieldPairing (openEdges a) V g +
              envFlux a (crossingClusterVertices (openEdges a) V) p) l r) /
        V.latticeVolume := by
  set C := crossingClusterVertices (openEdges a) V with hC
  have hG : ∀ u, envForm a C u u = 0 →
      (cubeFieldPairing (openEdges a) V g + envFlux a C p) u = 0 := by
    intro u hu
    rw [LinearMap.add_apply, envFlux_eq_zero_of_envForm p hu, add_zero]
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · subst hd0
      rw [cubeFieldPairing_apply]
      simp
    · exact cubeFieldPairing_eq_zero_of_envForm hd hP hV g hu
  obtain ⟨v, hv, hmax, heq⟩ := exists_isGreatest_eq_iInf_iSup a C {x | V.IsLatticeInterior x}
    (cubeFieldPairing (openEdges a) V g + envFlux a C p) hG
  rw [← heq]
  have hls : IsLeast (Set.range fun w : envCubeHarmonic a V =>
      (envForm a C w w / 2 - (cubeFieldPairing (openEdges a) V g w + envFlux a C p w)) /
        V.latticeVolume)
      (-(-(envForm a C v v / 2) + (cubeFieldPairing (openEdges a) V g + envFlux a C p) v) /
        V.latticeVolume) := by
    refine ⟨⟨⟨v, hv⟩, ?_⟩, ?_⟩
    · show (envForm a C v v / 2 - (cubeFieldPairing (openEdges a) V g v + envFlux a C p v)) /
          V.latticeVolume = _
      rw [LinearMap.add_apply]
      ring
    · rintro _ ⟨u, rfl⟩
      show _ ≤ (envForm a C u u / 2 - (cubeFieldPairing (openEdges a) V g u + envFlux a C p u)) /
        V.latticeVolume
      refine div_le_div_of_nonneg_right ?_ V.latticeVolume_pos.le
      have := hmax u.1 u.2
      simp only [LinearMap.add_apply] at this ⊢
      linarith
  exact hls.csInf_eq

/-- **Measurability of `μ_{g,p}`.** The quantity `1{partition event, V resolved} μ_{g,p}(V)` is
measurable. -/
theorem measurable_envCubeMuGen_indicator (V : TriadicCube d) (g : Vertex d → Fin d → ℝ)
    (p : Fin d → ℝ) :
    Measurable fun a : Environment d lam =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        envCubeMuGen a V g p else 0 := by
  set Vs := V.toIntegerCube.vertices with hVs
  let φ : Environment d lam → Option (Finset (Vertex d) × (↥Vs → Vertex d)) := fun a =>
    if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      some (crossingClusterVertices (openEdges a) V, fun x => partitionAnchor (openEdges a) x.1)
    else none
  let F : Option (Finset (Vertex d) × (↥Vs → Vertex d)) → Environment d lam → ℝ
    | none => fun _ => 0
    | some (S, anc) => fun a =>
        -(⨅ l : ↥S → ℚ, ⨆ r : ↥S → ℚ, dualObjective a S {x | V.IsLatticeInterior x}
          (fieldPairingOfAnchors V S anc g + envFlux a S p) l r) / V.latticeVolume
  refine measurable_of_measurable_on_fibres φ ?_ F ?_ ?_
  · rintro (_ | ⟨S, anc⟩)
    · have heq : φ ⁻¹' {none} = {a : Environment d lam |
          PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V}ᶜ := by
        ext a
        simp only [φ, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_setOf_eq]
        split_ifs with h <;> simp [h]
      rw [heq]
      exact (measurableSet_envPartitionEvent_resolved V).compl
    · have heq : φ ⁻¹' {some (S, anc)} =
          {a : Environment d lam |
              PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V} ∩
            ({a | crossingClusterVertices (openEdges a) V = S} ∩
              ⋂ x : ↥Vs, openEdges ⁻¹' {ω : Configuration d |
                PartitionEvent ω ∧ partitionAnchor ω x.1 = anc x}) := by
        ext a
        simp only [φ, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_setOf_eq, Set.mem_iInter]
        split_ifs with h
        · simp only [Option.some.injEq, Prod.mk.injEq, h, true_and, funext_iff]
        · simp only [h, false_and]
      rw [heq]
      refine (measurableSet_envPartitionEvent_resolved V).inter
        ((measurableSet_crossingClusterVertices_eq V S).inter (MeasurableSet.iInter fun x => ?_))
      exact measurable_openEdges (measurableSet_partitionAnchor_eq x.1 (anc x))
  · rintro (_ | ⟨S, anc⟩)
    · exact measurable_const
    · refine Measurable.div_const (Measurable.iInf fun l => Measurable.iSup fun r => ?_).neg _
      refine measurable_dualObjective S _ (G := fun a => fieldPairingOfAnchors V S anc g +
        envFlux a S p) (fun v => ?_) l r
      simp only [LinearMap.add_apply]
      exact measurable_const.add (measurable_envFlux_apply S p v)
  · intro a
    by_cases h : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
    · simp only [φ, F, if_pos h]
      rw [fieldPairingOfAnchors_eq]
      exact envCubeMuGen_eq_neg_iInf_iSup h.1 h.2 g p
    · simp only [φ, F, if_neg h]

end Measurable

end Rigidity.Conductance
