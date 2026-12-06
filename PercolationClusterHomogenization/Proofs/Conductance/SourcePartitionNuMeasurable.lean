import PercolationClusterHomogenization.Proofs.Conductance.SourcePartitionNu
import PercolationClusterHomogenization.Proofs.Conductance.Measurability
import PercolationClusterHomogenization.Proofs.Conductance.Quantities
import PercolationClusterHomogenization.Proofs.Partition.SourcePartitionMeasurability

/-!
# Bounds and measurability of `ν` for the partition of Armstrong and Dario

For the quantity `sourceNu` of `SourcePartitionNu.lean` (`ν(U, p)` built on the partition
`sourcePartitionCube`, with good cubes from side `3`):

* the supremum defining `sourceNu` is attained (`isGreatest_sourceNu`), so `0 ≤ ν(U, p)`
  (`sourceNu_nonneg`) and `ν(U, p) ≤ d |p|₁²` (`sourceNu_le`, Young's inequality on each edge,
  `neg_envForm_add_envFlux_le`, with `C_*(U) ⊆ cl_𝒫(U)`);
* `ν(U, p)` is the dual formula `inf_l sup_r` of `exists_isGreatest_eq_iInf_iSup`
  (`sourceNu_eq_iInf_iSup`);
* the pair `(cl_𝒫(U), C_*(U))` takes countably many values, each on a measurable set
  (`measurableSet_sourcePartitionClosure_cluster_eq`), hence `ν(U, p)` is measurable
  (`measurable_sourceNu`), bounded, and integrable under the environment law
  (`integrable_sourceNu`), with no partition event needed since `sourcePartitionCube` is total.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The objective of `ν(U, p)` for the partition of Armstrong and Dario at `v ∈ A_*(U)`. -/
noncomputable def sourceNuObjective (a : Environment d lam) (U : Finset (Vertex d))
    (p : Fin d → ℝ) (v : sourceHarmonic a U) : ℝ :=
  (-(envForm a (sourceClusterVertices (openEdges a) U) v v / 2) +
      envFlux a (sourceClusterVertices (openEdges a) U) p v) /
    ((sourcePartitionClosure (openEdges a) U).card : ℝ)

/-- The maximizer of `ν(U, p)`, with its first variation. -/
theorem exists_sourceNu_max (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    ∃ v : sourceHarmonic a U,
      (∀ w : sourceHarmonic a U,
        envForm a (sourceClusterVertices (openEdges a) U) w v =
          envFlux a (sourceClusterVertices (openEdges a) U) p w) ∧
      ∀ w : sourceHarmonic a U, sourceNuObjective a U p w ≤ sourceNuObjective a U p v := by
  obtain ⟨v, hv, hmin⟩ := exists_envForm_minimizer a (sourceHarmonic a U)
    (envFlux a (sourceClusterVertices (openEdges a) U) p)
    (fun w hw => envFlux_eq_zero_of_envForm p hw)
  refine ⟨⟨v, hv⟩, fun w => (hmin w.1 w.2).1, fun w => ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [(hmin w.1 w.2).2]

/-- `ν` is the greatest value of its objective: the supremum is attained. -/
theorem isGreatest_sourceNu (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    IsGreatest (Set.range (sourceNuObjective a U p)) (sourceNu a U p) := by
  obtain ⟨v, -, hle⟩ := exists_sourceNu_max a U p
  have heq : sourceNu a U p = sourceNuObjective a U p v :=
    le_antisymm (ciSup_le hle) (le_ciSup ⟨_, by rintro _ ⟨w, rfl⟩; exact hle w⟩ v)
  rw [heq]
  exact ⟨⟨v, rfl⟩, by rintro _ ⟨w, rfl⟩; exact hle w⟩

/-- The supremum defining `ν` is attained by a harmonic function. -/
theorem exists_sourceNu_maximizer (a : Environment d lam) (U : Finset (Vertex d))
    (p : Fin d → ℝ) :
    ∃ v : sourceHarmonic a U,
      (∀ w : sourceHarmonic a U,
        envForm a (sourceClusterVertices (openEdges a) U) w v =
          envFlux a (sourceClusterVertices (openEdges a) U) p w) ∧
      sourceNu a U p = sourceNuObjective a U p v := by
  obtain ⟨v, hvar, hle⟩ := exists_sourceNu_max a U p
  exact ⟨v, hvar,
    le_antisymm (ciSup_le hle) (le_ciSup ⟨_, by rintro _ ⟨w, rfl⟩; exact hle w⟩ v)⟩

/-- `ν` is nonnegative. -/
theorem sourceNu_nonneg (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    0 ≤ sourceNu a U p := by
  have h := (isGreatest_sourceNu a U p).2 ⟨0, rfl⟩
  simpa [sourceNuObjective] using h

/-- `ν(U, p) ≤ d |p|₁²`. -/
theorem sourceNu_le (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    sourceNu a U p ≤ d * (∑ i, |p i|) ^ 2 := by
  classical
  obtain ⟨⟨w, hw⟩, -, hν⟩ := exists_sourceNu_maximizer a U p
  rw [hν]
  have hnum := neg_envForm_add_envFlux_le a (sourceClusterVertices (openEdges a) U) p w
  have hsub : sourceClusterVertices (openEdges a) U ⊆ sourcePartitionClosure (openEdges a) U :=
    Finset.filter_subset _ _
  have hScl : ((sourceClusterVertices (openEdges a) U).card : ℝ) ≤
      ((sourcePartitionClosure (openEdges a) U).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hP : 0 ≤ (∑ i, |p i|) ^ 2 := sq_nonneg _
  show (-(envForm a (sourceClusterVertices (openEdges a) U) w w / 2) +
      envFlux a (sourceClusterVertices (openEdges a) U) p w) /
      ((sourcePartitionClosure (openEdges a) U).card : ℝ) ≤ d * (∑ i, |p i|) ^ 2
  rcases (Nat.cast_nonneg (α := ℝ) (sourcePartitionClosure (openEdges a) U).card).eq_or_lt
    with h0 | hpos
  · rw [← h0, div_zero]
    positivity
  · rw [div_le_iff₀ hpos]
    calc -(envForm a (sourceClusterVertices (openEdges a) U) w w / 2) +
          envFlux a (sourceClusterVertices (openEdges a) U) p w
        ≤ ((sourceClusterVertices (openEdges a) U).card : ℝ) *
            (2 * d * ((∑ i, |p i|) ^ 2 / 4)) := hnum
      _ ≤ ((sourcePartitionClosure (openEdges a) U).card : ℝ) *
            (2 * d * ((∑ i, |p i|) ^ 2 / 4)) := by gcongr
      _ ≤ d * (∑ i, |p i|) ^ 2 * ((sourcePartitionClosure (openEdges a) U).card : ℝ) := by
        have : 0 ≤ (d : ℝ) * (∑ i, |p i|) ^ 2 *
            ((sourcePartitionClosure (openEdges a) U).card : ℝ) := by positivity
        nlinarith

/-- `ν(U, p)` by the dual formula. -/
theorem sourceNu_eq_iInf_iSup (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    sourceNu a U p =
      (⨅ l : ↥(sourceClusterVertices (openEdges a) U) → ℚ,
        ⨆ r : ↥(sourceClusterVertices (openEdges a) U) → ℚ,
          dualObjective a (sourceClusterVertices (openEdges a) U)
            {x | x ∉ latticeBoundary (sourcePartitionClosure (openEdges a) U)}
            (envFlux a (sourceClusterVertices (openEdges a) U) p) l r) /
        ((sourcePartitionClosure (openEdges a) U).card : ℝ) := by
  obtain ⟨v, hv, hmax, heq⟩ := exists_isGreatest_eq_iInf_iSup a
    (sourceClusterVertices (openEdges a) U)
    {x | x ∉ latticeBoundary (sourcePartitionClosure (openEdges a) U)}
    (envFlux a (sourceClusterVertices (openEdges a) U) p)
    (fun u hu => envFlux_eq_zero_of_envForm p hu)
  rw [← heq]
  have hgr : IsGreatest (Set.range (sourceNuObjective a U p))
      ((-(envForm a (sourceClusterVertices (openEdges a) U) v v / 2) +
          envFlux a (sourceClusterVertices (openEdges a) U) p v) /
        ((sourcePartitionClosure (openEdges a) U).card : ℝ)) :=
    ⟨⟨⟨v, hv⟩, rfl⟩, by
      rintro _ ⟨u, rfl⟩
      exact div_le_div_of_nonneg_right (hmax u.1 u.2) (Nat.cast_nonneg _)⟩
  exact hgr.csSup_eq

open scoped Classical in
/-- `ν(U, p)` is a measurable function of the environment. -/
theorem measurable_sourceNu (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    Measurable fun a : Environment d lam => sourceNu a U p := by
  let φ : Environment d lam → Finset (Vertex d) × Finset (Vertex d) := fun a =>
    (sourcePartitionClosure (openEdges a) U, sourceClusterVertices (openEdges a) U)
  let F : Finset (Vertex d) × Finset (Vertex d) → Environment d lam → ℝ := fun t a =>
    (⨅ l : ↥t.2 → ℚ, ⨆ r : ↥t.2 → ℚ, dualObjective a t.2 {x | x ∉ latticeBoundary t.1}
      (envFlux a t.2 p) l r) / (t.1.card : ℝ)
  refine measurable_of_measurable_on_fibres φ ?_ F ?_ ?_
  · rintro ⟨cl, S⟩
    have heq : φ ⁻¹' {(cl, S)} = openEdges ⁻¹' {ω : Configuration d |
        sourcePartitionClosure ω U = cl ∧ sourceClusterVertices ω U = S} := by
      ext a
      simp only [φ, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.mk.injEq]
    rw [heq]
    exact measurable_openEdges (measurableSet_sourcePartitionClosure_cluster_eq U cl S)
  · rintro ⟨cl, S⟩
    refine Measurable.div_const (Measurable.iInf fun l => Measurable.iSup fun r => ?_) _
    exact measurable_dualObjective S _ (measurable_envFlux_apply S p) l r
  · intro a
    exact sourceNu_eq_iInf_iSup a U p

/-- `ν(U, p)` is integrable under the environment law. -/
theorem integrable_sourceNu [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    Integrable (fun a => sourceNu a U p) (environmentLaw d lam P₀ h.carried) := by
  refine (integrable_const (d * (∑ i, |p i|) ^ 2 : ℝ)).mono'
    (measurable_sourceNu U p).aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (sourceNu_nonneg a _ p)]
  exact sourceNu_le a _ p

/-- `ν(□_n, p)` is integrable under the environment law. -/
theorem integrable_sourceNu_cube [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (U : TriadicCube d) (p : Fin d → ℝ) :
    Integrable (fun a => sourceNu a U.toIntegerCube.vertices p)
      (environmentLaw d lam P₀ h.carried) :=
  integrable_sourceNu h _ p

end Rigidity.Conductance
