import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Interior margins of open cubes

The coordinate maximum metric identifies the margin to the boundary with
the distances to the faces.
-/

namespace PercolationClusterHomogenization.Continuum

open Set

private theorem openCube_eq_pi {d : ℕ} (a : Point d) (s : ℝ) :
    openCube a s = Set.pi Set.univ (fun i => Set.Ioo (a i) (a i + s)) := by
  ext x
  simp [openCube]

/-- A cube defined by strict coordinate inequalities is open. -/
theorem isOpen_openCube {d : ℕ} (a : Point d) (s : ℝ) : IsOpen (openCube a s) := by
  have heq : openCube a s = ⋂ i : Fin d,
      (fun x : Point d => x i) ⁻¹' Set.Ioo (a i) (a i + s) := by
    ext x
    simp [openCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

/-- For a positive side, the closure is the product of the closed coordinate intervals. -/
theorem closure_openCube {d : ℕ} (a : Point d) {s : ℝ} (hs : 0 < s) :
    closure (openCube a s) = Set.pi Set.univ (fun i => Set.Icc (a i) (a i + s)) := by
  rw [openCube_eq_pi, closure_pi_set]
  apply Set.pi_congr rfl
  intro i _
  exact closure_Ioo (show a i ≠ a i + s by linarith)

/-- Replacing one coordinate of an interior point by a face endpoint gives a boundary point. -/
theorem update_mem_frontier_openCube {d : ℕ} {a x : Point d} {s b : ℝ}
    (hs : 0 < s) (hx : x ∈ openCube a s) (i : Fin d)
    (hb : b = a i ∨ b = a i + s) : Function.update x i b ∈ frontier (openCube a s) := by
  rw [frontier, (isOpen_openCube a s).interior_eq, closure_openCube a hs]
  refine ⟨?_, ?_⟩
  · intro j _
    by_cases hji : j = i
    · subst j
      rcases hb with rfl | rfl
      · simpa using (show a i ≤ a i + s by linarith)
      · simpa using (show a i ≤ a i + s by linarith)
    · have hj := hx j
      simpa only [Function.update_of_ne hji, Set.mem_Icc] using ⟨hj.1.le, hj.2.le⟩
  · intro h
    have hi := h i
    rcases hb with rfl | rfl
    · exact (lt_irrefl (a i)) (by simpa only [Function.update_self] using hi.1)
    · exact (lt_irrefl (a i + s)) (by simpa only [Function.update_self] using hi.2)

/-- The boundary distance is at most the distance from any interior point to a face. -/
theorem cubeBoundaryDistance_le_dist_face {d : ℕ} {a x : Point d} {U : Set (Point d)}
    {s b : ℝ} (hs : 0 < s) (hxU : x ∈ U) (hx : x ∈ openCube a s) (i : Fin d)
    (hb : b = a i ∨ b = a i + s) :
    cubeBoundaryDistance (openCube a s) U ≤ dist (x i) b := by
  have hy := update_mem_frontier_openCube hs hx i hb
  have hdist : dist x (Function.update x i b) ≤ dist (x i) b := by
    apply (dist_pi_le_iff dist_nonneg).2
    intro j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
    · rw [Function.update_of_ne hji, dist_self]
      exact dist_nonneg
  unfold cubeBoundaryDistance
  have hbelow : BddBelow {r | ∃ u ∈ U, ∃ v ∈ frontier (openCube a s), r = dist u v} :=
    ⟨0, by rintro _ ⟨u, _, v, _, rfl⟩; exact dist_nonneg⟩
  exact (csInf_le hbelow ⟨x, hxU, Function.update x i b, hy, rfl⟩).trans hdist

/-- A positive-side cube whose closure lies inside an open cube has positive boundary distance. -/
theorem cubeBoundaryDistance_pos_of_closure_subset {d : ℕ} [Nonempty (Fin d)]
    {a b : Point d} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsub : closure (openCube b t) ⊆ openCube a s) :
    0 < cubeBoundaryDistance (openCube a s) (openCube b t) := by
  let x : Point d := fun j => b j + t / 2
  have hx : x ∈ openCube b t := by
    intro j
    dsimp [x]
    constructor <;> linarith
  let i : Fin d := Classical.arbitrary _
  have hy := update_mem_frontier_openCube hs (hsub (subset_closure hx)) i
    (Or.inl (rfl : a i = a i))
  have hclosed : IsCompact (closure (openCube b t)) := by
    rw [closure_openCube b ht]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hdisjoint : Disjoint (closure (openCube b t)) (frontier (openCube a s)) :=
    ((disjoint_frontier_iff_isOpen.mpr (isOpen_openCube a s)).symm).mono_left hsub
  obtain ⟨r, hr, hrbound⟩ := Metric.exists_pos_forall_lt_edist hclosed
    isClosed_frontier hdisjoint
  unfold cubeBoundaryDistance
  have hne : {z | ∃ u ∈ openCube b t, ∃ v ∈ frontier (openCube a s),
      z = dist u v}.Nonempty :=
    ⟨_, x, hx, Function.update x i (a i), hy, rfl⟩
  have hrle : (r : ℝ) ≤ sInf {z | ∃ u ∈ openCube b t, ∃ v ∈ frontier (openCube a s),
      z = dist u v} := by
    apply le_csInf hne
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have h := hrbound u (subset_closure hu) v hv
    rw [edist_nndist, ENNReal.coe_lt_coe] at h
    rw [dist_nndist]
    exact_mod_cast h.le
  exact (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr).trans_le hrle

end PercolationClusterHomogenization.Continuum
