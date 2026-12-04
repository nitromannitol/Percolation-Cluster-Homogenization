import PercolationClusterHomogenization.Proofs.Cluster.JointCenteredFiniteMeyersGood

/-!
# Comparison of centered stopping cubes

A stable joint test controls both centered stopping constructions at every
vertex of the testing cube.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External GeneralDim

variable {d : ℕ}

/-- Taking parents preserves a single influence step. -/
theorem influenceStep_parent_parent {Q R : TriadicCube d} (h : Q.InfluenceStep R) :
    Q.parent.InfluenceStep R.parent := by
  obtain ⟨hs, a, ha, b, hb, hab⟩ := h
  refine ⟨?_, a, Q.vertices_subset_parent ha, b, R.parent.vertices_subset_parent hb, hab⟩
  simp only [TriadicCube.parent] at hs ⊢
  omega

/-- Taking parents preserves influence chains. -/
theorem parent_mem_influence_parent {Q R : TriadicCube d} (h : R ∈ Q.influence) :
    R.parent ∈ Q.parent.influence := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (influenceStep_parent_parent hs)

/-- Every grandchild of a stable joint cube is stable for the unshifted test. -/
theorem grandchild_mem_stableGood_unshifted {ε K : ℝ} {ω : Configuration d}
    {P : TriadicCube d} (hP : P ∈ TriadicCube.stableGood
      (jointCenteredFiniteMeyersGood ε K ω)) (a b : Fin d → Fin 3) :
    (P.child a).child b ∈ TriadicCube.stableGood
      (unshiftedCenteredFiniteMeyersGood ε K ω) := by
  have hs : 4 ≤ P.scale := (hP P.mem_influence_self).1
  intro R hR
  have hproj := parent_mem_influence_parent (parent_mem_influence_parent hR)
  have hp : ((P.child a).child b).parent.parent = P := by
    rw [TriadicCube.child_parent _ _ (by simp only [TriadicCube.child]; omega),
      TriadicCube.child_parent _ _ (by omega)]
  rw [hp] at hproj
  have hgood := (hP hproj).2 R.parent.digit R.digit
  simpa only [TriadicCube.parent_child] using hgood

/-- Every child of a stable joint cube is stable for the central-child test. -/
theorem child_mem_stableGood_centered {ε K : ℝ} {ω : Configuration d}
    {P : TriadicCube d} (hP : P ∈ TriadicCube.stableGood
      (jointCenteredFiniteMeyersGood ε K ω)) (a : Fin d → Fin 3) :
    P.child a ∈ TriadicCube.stableGood (centeredFiniteMeyersGood ε K ω) := by
  have hs : 4 ≤ P.scale := (hP P.mem_influence_self).1
  intro R hR
  have hscale : 3 ≤ R.scale := by
    have hle := TriadicCube.scale_le_of_mem_influence hR
    simp only [TriadicCube.child] at hle
    omega
  apply (centralChild_mem_unshiftedCenteredFiniteMeyersGood_iff ε K ω R hscale).1
  have hproj := parent_mem_influence_parent hR
  rw [TriadicCube.child_parent _ _ (by omega)] at hproj
  have hgood := (hP hproj).2 R.digit (fun _ => 1)
  simpa only [TriadicCube.parent_child] using hgood

/-- A stable joint cube bounds the sides of both stopping cubes at a common vertex. -/
theorem stopping_sides_le_of_mem_stableGood_joint {ε K : ℝ} {ω : Configuration d}
    {P U C : TriadicCube d} {x : Vertex d}
    (hP : P ∈ TriadicCube.stableGood (jointCenteredFiniteMeyersGood ε K ω))
    (hxP : x ∈ P.vertices) (hxU : x ∈ U.vertices)
    (hU : U.IsStopping (unshiftedCenteredFiniteMeyersGood ε K ω))
    (hxC : x ∈ C.vertices) (hC : C.IsStopping (centeredFiniteMeyersGood ε K ω)) :
    U.side ≤ P.side ∧ C.side ≤ P.side := by
  have hs : 4 ≤ P.scale := (hP P.mem_influence_self).1
  obtain ⟨a, ha⟩ := P.mem_child_of_mem (by omega) hxP
  obtain ⟨b, hb⟩ := (P.child a).mem_child_of_mem (by simp only [TriadicCube.child]; omega) ha
  have hu := hU.scale_le_of_mem (grandchild_mem_stableGood_unshifted hP a b) hb hxU
  have hc := hC.scale_le_of_mem (child_mem_stableGood_centered hP a) ha hxC
  constructor <;> apply pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) <;>
    simp only [TriadicCube.child] at * <;> omega

/-- Both centered stopping constructions have maximal cubes at each point of a
stable joint cube, and their sides are bounded by its side. -/
theorem exists_maximalStopping_sides_le_of_mem_stableGood_joint
    {ε K : ℝ} {ω : Configuration d} {P : TriadicCube d} {x : Vertex d}
    (hP : P ∈ TriadicCube.stableGood (jointCenteredFiniteMeyersGood ε K ω))
    (hxP : x ∈ P.vertices) :
    ∃ U C : TriadicCube d, x ∈ U.vertices ∧
      U.IsMaximalStopping (unshiftedCenteredFiniteMeyersGood ε K ω) ∧
      x ∈ C.vertices ∧ C.IsMaximalStopping (centeredFiniteMeyersGood ε K ω) ∧
      U.side ≤ P.side ∧ C.side ≤ P.side := by
  have hs : 4 ≤ P.scale := (hP P.mem_influence_self).1
  obtain ⟨a, ha⟩ := P.mem_child_of_mem (by omega) hxP
  obtain ⟨b, hb⟩ := (P.child a).mem_child_of_mem (by simp only [TriadicCube.child]; omega) ha
  obtain ⟨U, ⟨hxU, hU⟩, _⟩ := TriadicCube.existsUnique_isMaximalStopping_of_mem_stableGood
    (grandchild_mem_stableGood_unshifted hP a b) hb
  obtain ⟨C, ⟨hxC, hC⟩, _⟩ := TriadicCube.existsUnique_isMaximalStopping_of_mem_stableGood
    (child_mem_stableGood_centered hP a) ha
  exact ⟨U, C, hxU, hU, hxC, hC,
    stopping_sides_le_of_mem_stableGood_joint hP hxP hxU hU.1 hxC hC.1⟩

end Rigidity.Proofs.Cluster
