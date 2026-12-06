import PercolationClusterHomogenization.Proofs.Partition.SourcePartition
import PercolationClusterHomogenization.Proofs.Partition.Measurability

/-!
# Measurability of the partition of Armstrong and Dario

Cells of the partition of `SourcePartition.lean` are unique, so `sourcePartitionCube ω x` is the
cell at `x` when there is one (`sourcePartitionCube_eq_of_isSourceCellAt`). Goodness of a fixed
cube (with good cubes from side `3`), stopping and cell events, the value of `□_𝒫(x)`, and the
pair `(cl_𝒫(U), C_*(U))` of a finite set `U` are measurable events, each a countable combination
of measurable connection events inside finite regions (AD18.tex:632–662, 1136–1140).
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation MeasureTheory Rigidity.External

variable {d : ℕ}

/-- Two cells at the same vertex coincide: they have the same scale by maximality, and share `x`. -/
theorem IsSourceCellAt.unique {ω : Configuration d} {x : Vertex d} {Q R : TriadicCube d}
    (hQ : IsSourceCellAt ω x Q) (hR : IsSourceCellAt ω x R) : Q = R :=
  TriadicCube.eq_of_mem_of_scale_eq (le_antisymm (hR.2 Q hQ.1) (hQ.2 R hR.1)) hQ.1.1 hR.1.1

/-- If `Q` is the cell at `x`, then `Q` is the cube of the partition at `x`. -/
theorem sourcePartitionCube_eq_of_isSourceCellAt {ω : Configuration d} {x : Vertex d}
    {Q : TriadicCube d} (hQ : IsSourceCellAt ω x Q) : sourcePartitionCube ω x = Q := by
  classical
  have h : ∃ R : TriadicCube d, IsSourceCellAt ω x R := ⟨Q, hQ⟩
  rw [sourcePartitionCube, dif_pos h]
  exact (Classical.choose_spec h).unique hQ

/-- If there is no cell at `x`, the cube of the partition at `x` is `{x}`. -/
theorem sourcePartitionCube_eq_of_not_exists {ω : Configuration d} {x : Vertex d}
    (h : ¬ ∃ Q : TriadicCube d, IsSourceCellAt ω x Q) :
    sourcePartitionCube ω x = ⟨0, x⟩ := by
  classical
  rw [sourcePartitionCube, dif_neg h]

/-- Goodness of a triadic cube, with good cubes from side `3`, is measurable. -/
theorem TriadicCube.measurableSet_mem_sourceGoodCubes (Q : TriadicCube d) :
    MeasurableSet {ω : Configuration d | Q ∈ TriadicCube.sourceGoodCubes ω} :=
  TriadicCube.measurableSet_mem_goodOfWellConnected TriadicCube.sourceWellConnectedCubes
    (fun R => R.measurableSet_wellConnectedIn _) Q

/-- Stability of a triadic cube, with good cubes from side `3`, is measurable. -/
theorem TriadicCube.measurableSet_mem_stableGood_sourceGoodCubes (Q : TriadicCube d) :
    MeasurableSet
      {ω : Configuration d | Q ∈ TriadicCube.stableGood (TriadicCube.sourceGoodCubes ω)} :=
  TriadicCube.measurableSet_mem_stableGood TriadicCube.sourceGoodCubes
    TriadicCube.measurableSet_mem_sourceGoodCubes Q

/-- The event that `Q` is a stopping cube at `x` is measurable. -/
theorem measurableSet_isSourceStoppingAt (x : Vertex d) (Q : TriadicCube d) :
    MeasurableSet {ω : Configuration d | IsSourceStoppingAt ω x Q} := by
  refine measurableSet_setOf.2 (measurable_const.and
    ((measurableSet_setOf.1 Q.measurableSet_mem_stableGood_sourceGoodCubes).and
      (Measurable.exists fun digits => ?_)))
  exact (measurableSet_setOf.1
    (Q.child digits).measurableSet_mem_stableGood_sourceGoodCubes).not

/-- The event that `Q` is the cell at `x` is measurable. -/
theorem measurableSet_isSourceCellAt (x : Vertex d) (Q : TriadicCube d) :
    MeasurableSet {ω : Configuration d | IsSourceCellAt ω x Q} :=
  measurableSet_setOf.2 ((measurableSet_setOf.1 (measurableSet_isSourceStoppingAt x Q)).and
    (Measurable.forall fun R =>
      (measurableSet_setOf.1 (measurableSet_isSourceStoppingAt x R)).imp measurable_const))

/-- The event that `□_𝒫(x)` is a given cube is measurable. -/
theorem measurableSet_sourcePartitionCube_eq (x : Vertex d) (Q : TriadicCube d) :
    MeasurableSet {ω : Configuration d | sourcePartitionCube ω x = Q} := by
  have heq : {ω : Configuration d | sourcePartitionCube ω x = Q} =
      {ω | IsSourceCellAt ω x Q} ∪
        ({ω | ∀ R : TriadicCube d, ¬ IsSourceCellAt ω x R} ∩
          {_ω | (⟨0, x⟩ : TriadicCube d) = Q}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
    by_cases h : ∃ R : TriadicCube d, IsSourceCellAt ω x R
    · obtain ⟨R, hR⟩ := h
      rw [sourcePartitionCube_eq_of_isSourceCellAt hR]
      constructor
      · rintro rfl
        exact Or.inl hR
      · rintro (h1 | ⟨h2, -⟩)
        · exact h1.unique hR |>.symm
        · exact absurd hR (h2 R)
    · rw [sourcePartitionCube_eq_of_not_exists h]
      constructor
      · intro hc
        exact Or.inr ⟨fun R hR => h ⟨R, hR⟩, hc⟩
      · rintro (h1 | ⟨-, h2⟩)
        · exact absurd ⟨Q, h1⟩ h
        · exact h2
  rw [heq]
  refine (measurableSet_isSourceCellAt x Q).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact measurableSet_setOf.2 (Measurable.forall fun R =>
    (measurableSet_setOf.1 (measurableSet_isSourceCellAt x R)).not)

/-- The scale of `□_𝒫(x)` is a measurable function of the configuration. -/
theorem measurable_sourcePartitionCube_scale (x : Vertex d) :
    Measurable fun ω : Configuration d => (sourcePartitionCube ω x).scale := by
  refine measurable_to_countable' fun n => ?_
  have heq : (fun ω : Configuration d => (sourcePartitionCube ω x).scale) ⁻¹' {n} =
      ⋃ Q : {Q : TriadicCube d // Q.scale = n}, {ω | sourcePartitionCube ω x = Q.1} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_setOf_eq,
      Subtype.exists, exists_prop]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨Q, hQ, h⟩
      rw [h, hQ]
  rw [heq]
  exact MeasurableSet.iUnion fun Q => measurableSet_sourcePartitionCube_eq x Q.1

/-- The side `3 ^ scale` of `□_𝒫(x)`, as a real number, is a measurable function of the
configuration. -/
theorem measurable_three_pow_sourcePartitionCube_scale (x : Vertex d) :
    Measurable fun ω : Configuration d => (3 : ℝ) ^ (sourcePartitionCube ω x).scale :=
  (measurable_from_top (f := fun n : ℕ => (3 : ℝ) ^ n)).comp
    (measurable_sourcePartitionCube_scale x)

/-- The event that the closure and the cluster of a finite set are given finite sets, as a
countable union over the cubes `□_𝒫(z)`, `z ∈ U`. -/
theorem sourcePartitionClosure_cluster_eq_iUnion (U cl₀ S₀ : Finset (Vertex d)) :
    {ω : Configuration d | sourcePartitionClosure ω U = cl₀ ∧
      sourceClusterVertices ω U = S₀} =
      ⋃ Q ∈ {Q : ↥U → TriadicCube d | ∀ x, x ∈ cl₀ ↔ ∃ z : ↥U, x ∈ (Q z).vertices},
      (⋂ z : ↥U, {ω | sourcePartitionCube ω z.1 = Q z}) ∩
        {ω | ∀ y, y ∈ S₀ ↔ (y ∈ cl₀ ∧ ∃ z : ↥U, ∃ x ∈ (Q z).crossingCluster ω,
          (openIn ω ↑cl₀).Reachable x y)} := by
  classical
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, exists_prop]
  constructor
  · rintro ⟨hcl, hS⟩
    refine ⟨fun z => sourcePartitionCube ω z.1, fun x => ?_, fun z => rfl, fun y => ?_⟩
    · rw [← hcl]
      simp only [sourcePartitionClosure, Finset.mem_biUnion,
        TriadicCube.mem_toIntegerCube_vertices]
      exact ⟨fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩, fun ⟨z, hx⟩ => ⟨z.1, z.2, hx⟩⟩
    · rw [← hS, sourceClusterVertices, Finset.mem_filter, hcl]
      exact ⟨fun ⟨h1, z, hz, x, hx, hr⟩ => ⟨h1, ⟨z, hz⟩, x, hx, hr⟩,
        fun ⟨h1, z, x, hx, hr⟩ => ⟨h1, z.1, z.2, x, hx, hr⟩⟩
  · rintro ⟨Q, hQ, h, hS⟩
    have hcl : sourcePartitionClosure ω U = cl₀ := by
      refine Finset.ext fun x => ?_
      rw [hQ x]
      simp only [sourcePartitionClosure, Finset.mem_biUnion,
        TriadicCube.mem_toIntegerCube_vertices]
      constructor
      · rintro ⟨z, hz, hx⟩
        refine ⟨⟨z, hz⟩, ?_⟩
        rw [← h ⟨z, hz⟩]
        exact hx
      · rintro ⟨z, hx⟩
        refine ⟨z.1, z.2, ?_⟩
        rw [h z]
        exact hx
    refine ⟨hcl, Finset.ext fun y => ?_⟩
    rw [hS y, sourceClusterVertices, Finset.mem_filter, hcl]
    constructor
    · rintro ⟨h1, z, hz, x, hx, hr⟩
      refine ⟨h1, ⟨z, hz⟩, x, ?_, hr⟩
      rw [← h ⟨z, hz⟩]
      exact hx
    · rintro ⟨h1, z, x, hx, hr⟩
      refine ⟨h1, z.1, z.2, x, ?_, hr⟩
      rw [h z]
      exact hx

/-- The event that the closure and the cluster of a finite set are given finite sets is
measurable. -/
theorem measurableSet_sourcePartitionClosure_cluster_eq (U cl₀ S₀ : Finset (Vertex d)) :
    MeasurableSet {ω : Configuration d | sourcePartitionClosure ω U = cl₀ ∧
      sourceClusterVertices ω U = S₀} := by
  classical
  rw [sourcePartitionClosure_cluster_eq_iUnion U cl₀ S₀]
  refine MeasurableSet.biUnion (Set.to_countable _) fun Q _ => ?_
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun z => measurableSet_sourcePartitionCube_eq z.1 (Q z)) ?_
  refine measurableSet_setOf.2 (Measurable.forall fun y => ?_)
  have hr : ∀ (z : ↥U) (x : Vertex d), Measurable fun ω : Configuration d =>
      x ∈ (Q z).crossingCluster ω ∧ (openIn ω ↑cl₀).Reachable x y := fun z x =>
    (measurableSet_setOf.1 ((Q z).measurableSet_mem_crossingCluster x)).and
      (measurableSet_setOf.1 (measurableSet_openIn_reachable _ x y))
  have hex : Measurable fun ω : Configuration d => ∃ z : ↥U, ∃ x : Vertex d,
      x ∈ (Q z).crossingCluster ω ∧ (openIn ω ↑cl₀).Reachable x y :=
    Measurable.exists fun z => Measurable.exists fun x => hr z x
  refine (measurable_const (a := y ∈ S₀)).iff (measurable_const.and hex)

end Rigidity.Percolation
