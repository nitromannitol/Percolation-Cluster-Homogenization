import PercolationClusterHomogenization.Proofs.Conductance.Duality
import PercolationClusterHomogenization.Proofs.Partition.Measurability
import PercolationClusterHomogenization.Percolation.RestrictedReachability

/-!
# Measurability of `μ` and `ν` on the partition event

`ν(U, p)` and, on the partition event, `μ(U, q)` are given by the dual formula of
`exists_isGreatest_eq_iInf_iSup`, an infimum and a supremum over countable sets of expressions that
are polynomials in finitely many conductances once the closure `cl_𝒫(U)`, the cluster `C_*(U)` and
the anchors are fixed (`envNu_eq_iInf_iSup`, `envMu_eq_neg_iInf_iSup`). These discrete data take
countably many values, each on a measurable set of the partition event
(`measurableSet_partitionClosure_cluster_eq`), so `1_P ν(U, p)` and `1_P μ(U, q)` are measurable.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

theorem measurable_edgeConductance (x y : Vertex d) :
    Measurable fun a : Environment d lam => edgeConductance a x y := by
  classical
  by_cases h : (nearestNeighborGraph d).Adj x y
  · simp only [edgeConductance, dif_pos h]
    exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · simp only [edgeConductance, dif_neg h]
    exact measurable_const

theorem measurable_envFlux_apply (S : Finset (Vertex d)) (p : Fin d → ℝ)
    (v : FiniteClusterFun S) : Measurable fun a : Environment d lam => envFlux a S p v := by
  simp only [envFlux_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (measurable_const.mul (measurable_edgeConductance x.1 y.1)).mul measurable_const)

theorem measurable_dualObjective (S : Finset (Vertex d)) (T : Set (Vertex d))
    {G : Environment d lam → Module.Dual ℝ (FiniteClusterFun S)}
    (hG : ∀ v, Measurable fun a => G a v) (l r : ↥S → ℚ) :
    Measurable fun a : Environment d lam => dualObjective a S T (G a) l r := by
  classical
  simp only [dualObjective, dualObjectiveReal, envForm_apply, envOperatorAt_apply]
  refine (((measurable_const.mul ?_).div_const 2).neg.add (hG _)).add ?_
  · exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
      (measurable_const.mul (measurable_edgeConductance x.1 y.1)).mul measurable_const
  · exact Finset.measurable_sum _ fun x _ => measurable_const.mul
      (Finset.measurable_sum _ fun y _ => (measurable_edgeConductance x.1 y.1).mul measurable_const)

/-- A function given on each fibre of a map to a countable type with measurable fibres by a
measurable function is measurable. -/
theorem measurable_of_measurable_on_fibres {Ω T : Type*} [MeasurableSpace Ω] [Countable T]
    (φ : Ω → T) (hφ : ∀ t, MeasurableSet (φ ⁻¹' {t})) {g : Ω → ℝ} (F : T → Ω → ℝ)
    (hF : ∀ t, Measurable (F t)) (hgF : ∀ ω, g ω = F (φ ω) ω) : Measurable g := by
  intro s hs
  have heq : g ⁻¹' s = ⋃ t, φ ⁻¹' {t} ∩ F t ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨φ ω, rfl, by rw [← hgF]; exact h⟩
    · rintro ⟨t, rfl, h⟩
      rw [hgF]
      exact h
  rw [heq]
  exact MeasurableSet.iUnion fun t => (hφ t).inter (hF t hs)

/-- On the partition event, the closure of a finite set is a measurable function of the
configuration with countably many values. -/
theorem measurableSet_partitionClosure_eq (U cl₀ : Finset (Vertex d)) :
    MeasurableSet {ω : Configuration d | PartitionEvent ω ∧ partitionClosure ω U = cl₀} := by
  have heq : {ω : Configuration d | PartitionEvent ω ∧ partitionClosure ω U = cl₀} =
      {ω | PartitionEvent ω} ∩
        ⋃ Q ∈ {Q : ↥U → TriadicCube d | ∀ x, x ∈ cl₀ ↔ ∃ z : ↥U, x ∈ (Q z).vertices},
          ⋂ z : ↥U, {ω | PartitionEvent ω ∧ partitionCube ω z.1 = Q z} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · rintro ⟨hP, hcl⟩
      refine ⟨hP, fun z => partitionCube ω z.1, fun x => ?_, fun z => ⟨hP, rfl⟩⟩
      rw [← hcl, mem_partitionClosure]
      exact ⟨fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩, fun ⟨z, hx⟩ => ⟨z.1, z.2, hx⟩⟩
    · rintro ⟨hP, Q, hQ, h⟩
      refine ⟨hP, Finset.ext fun x => ?_⟩
      rw [mem_partitionClosure, hQ x]
      constructor
      · rintro ⟨z, hz, hx⟩
        refine ⟨⟨z, hz⟩, ?_⟩
        rw [← (h ⟨z, hz⟩).2]
        exact hx
      · rintro ⟨z, hx⟩
        refine ⟨z.1, z.2, ?_⟩
        rw [(h z).2]
        exact hx
  rw [heq]
  exact measurableSet_partitionEvent.inter (MeasurableSet.biUnion (Set.to_countable _)
    fun Q _ => MeasurableSet.iInter fun z => measurableSet_partitionCube_eq z.1 (Q z))

/-- On the partition event, the closure and the cluster of a finite set are measurable functions
of the configuration with countably many values. -/
theorem measurableSet_partitionClosure_cluster_eq (U cl₀ S₀ : Finset (Vertex d)) :
    MeasurableSet {ω : Configuration d | PartitionEvent ω ∧ partitionClosure ω U = cl₀ ∧
      partitionClosureClusterVertices ω U = S₀} := by
  classical
  have heq : {ω : Configuration d | PartitionEvent ω ∧ partitionClosure ω U = cl₀ ∧
      partitionClosureClusterVertices ω U = S₀} =
      {ω | PartitionEvent ω ∧ partitionClosure ω U = cl₀} ∩
        ⋃ A : ↥U → Vertex d,
          (⋂ z : ↥U, {ω | PartitionEvent ω ∧ partitionAnchor ω z.1 = A z}) ∩
            {ω | ∀ y, y ∈ S₀ ↔ (y ∈ cl₀ ∧ ∃ z : ↥U, (openIn ω ↑cl₀).Reachable (A z) y)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hP, hcl, hS⟩
      refine ⟨⟨hP, hcl⟩, fun z => partitionAnchor ω z.1, fun z => ⟨hP, rfl⟩, fun y => ?_⟩
      rw [← hS, partitionClosureClusterVertices, Finset.mem_filter, hcl]
      simp only [setCluster, Set.mem_setOf_eq, hcl]
      exact ⟨fun ⟨h1, z, hz, hr⟩ => ⟨h1, ⟨z, hz⟩, hr⟩, fun ⟨h1, z, hr⟩ => ⟨h1, z.1, z.2, hr⟩⟩
    · rintro ⟨⟨hP, hcl⟩, A, hA, hS⟩
      refine ⟨hP, hcl, Finset.ext fun y => ?_⟩
      rw [hS y, partitionClosureClusterVertices, Finset.mem_filter, hcl]
      simp only [setCluster, Set.mem_setOf_eq, hcl]
      constructor
      · rintro ⟨h1, z, hz, hr⟩
        refine ⟨h1, ⟨z, hz⟩, ?_⟩
        rw [← (hA ⟨z, hz⟩).2]
        exact hr
      · rintro ⟨h1, z, hr⟩
        refine ⟨h1, z.1, z.2, ?_⟩
        rw [(hA z).2]
        exact hr
  have h1 := measurableSet_partitionClosure_eq U cl₀
  have h2 : ∀ A : ↥U → Vertex d, MeasurableSet
      (⋂ z : ↥U, {ω : Configuration d | PartitionEvent ω ∧ partitionAnchor ω z.1 = A z}) :=
    fun A => MeasurableSet.iInter fun z => measurableSet_partitionAnchor_eq z.1 (A z)
  have h3 : ∀ A : ↥U → Vertex d, MeasurableSet {ω : Configuration d |
      ∀ y, y ∈ S₀ ↔ (y ∈ cl₀ ∧ ∃ z : ↥U, (openIn ω ↑cl₀).Reachable (A z) y)} := by
    intro A
    refine measurableSet_setOf.2 (Measurable.forall fun y => ?_)
    have hr : ∀ z : ↥U, Measurable fun ω : Configuration d =>
        (openIn ω ↑cl₀).Reachable (A z) y :=
      fun z => measurableSet_setOf.1 (measurableSet_openIn_reachable _ (A z) y)
    exact measurable_const.iff (measurable_const.and (Measurable.exists hr))
  rw [heq]
  exact h1.inter (MeasurableSet.iUnion fun A => (h2 A).inter (h3 A))

/-- `ν(U, p)` by the dual formula. -/
theorem envNu_eq_iInf_iSup (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    envNu a U p = (⨅ l : ↥(envCluster a U) → ℚ, ⨆ r : ↥(envCluster a U) → ℚ,
      dualObjective a (envCluster a U) {x | x ∉ latticeBoundary (envClosure a U)}
        (envFlux a (envCluster a U) p) l r) / ((envClosure a U).card : ℝ) := by
  obtain ⟨v, hv, hmax, heq⟩ := exists_isGreatest_eq_iInf_iSup a (envCluster a U)
    {x | x ∉ latticeBoundary (envClosure a U)} (envFlux a (envCluster a U) p)
    (fun u hu => envFlux_eq_zero_of_envForm p hu)
  rw [← heq]
  have hgr : IsGreatest (Set.range (envNuObjective a U p))
      ((-(envForm a (envCluster a U) v v / 2) + envFlux a (envCluster a U) p v) /
        ((envClosure a U).card : ℝ)) :=
    ⟨⟨⟨v, hv⟩, rfl⟩, by
      rintro _ ⟨u, rfl⟩
      exact div_le_div_of_nonneg_right (hmax u.1 u.2) (Nat.cast_nonneg _)⟩
  exact hgr.csSup_eq

/-- On the partition event, a function of zero energy on `C_*(U)` has zero coarse pairing, in every
dimension (for `d = 0` there are no lattice edges). -/
theorem partitionClosureMuPairing_eq_zero_of_envForm' {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : Finset (Vertex d)) (q : Fin d → ℝ)
    {u : FiniteClusterFun (envCluster a U)} (hu : envForm a (envCluster a U) u u = 0) :
    partitionClosureMuPairing (openEdges a) U q u = 0 := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    rw [partitionClosureMuPairing_apply, latticeEdgePairing]
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => i.elim0
  · exact partitionClosureMuPairing_eq_zero_of_envForm hd hP U q hu

/-- On the partition event, `μ(U, q)` by the dual formula. -/
theorem envMu_eq_neg_iInf_iSup {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : Finset (Vertex d)) (q : Fin d → ℝ) :
    envMu a U q = -(⨅ l : ↥(envCluster a U) → ℚ, ⨆ r : ↥(envCluster a U) → ℚ,
      dualObjective a (envCluster a U) {x | x ∉ latticeBoundary (envClosure a U)}
        (partitionClosureMuPairing (openEdges a) U q) l r) / ((envClosure a U).card : ℝ) := by
  obtain ⟨v, hv, hmax, heq⟩ := exists_isGreatest_eq_iInf_iSup a (envCluster a U)
    {x | x ∉ latticeBoundary (envClosure a U)} (partitionClosureMuPairing (openEdges a) U q)
    (fun u hu => partitionClosureMuPairing_eq_zero_of_envForm' hP U q hu)
  rw [← heq]
  have hls : IsLeast (Set.range (envMuObjective a U q))
      (-(-(envForm a (envCluster a U) v v / 2) + partitionClosureMuPairing (openEdges a) U q v) /
        ((envClosure a U).card : ℝ)) := by
    refine ⟨⟨⟨v, hv⟩, ?_⟩, ?_⟩
    · show (envForm a (envCluster a U) v v / 2 - partitionClosureMuPairing (openEdges a) U q v) /
          ((envClosure a U).card : ℝ) = _
      ring
    · rintro _ ⟨u, rfl⟩
      show _ ≤ (envForm a (envCluster a U) u u / 2 -
        partitionClosureMuPairing (openEdges a) U q u) / ((envClosure a U).card : ℝ)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      linarith [hmax u.1 u.2]
  exact hls.csInf_eq

end Rigidity.Conductance
