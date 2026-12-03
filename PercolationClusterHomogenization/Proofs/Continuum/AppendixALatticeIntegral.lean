import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeNormalization

/-!
# Integrals over centered lattice cells

The integral over the physical cube is the sum of the integrals over its
half-open lattice cells.
-/

open MeasureTheory Set LatticeProb.Percolation Rigidity.Percolation
open scoped BigOperators

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- Each lattice cell is measurable. -/
theorem measurableSet_appendixALatticeCell {d : ℕ} (h : ℝ) (z : Vertex d) :
    MeasurableSet (appendixALatticeCell h z) := by
  have heq : appendixALatticeCell h z = Set.pi Set.univ (fun i : Fin d =>
      Set.Ico (h * ((z i : ℝ) - 1 / 2)) (h * ((z i : ℝ) + 1 / 2))) := by
    ext x
    simp [appendixALatticeCell]
  rw [heq]
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

/-- Every vertex of the lattice cube has its physical center in the half-open cube. -/
theorem latticeCenter_mem_appendixAHalfOpenCube (d m N : ℕ) (z : Vertex d)
    (hz : z ∈ (originCube d (m + N)).toIntegerCube.vertices) :
    (fun i => ((3 : ℝ) ^ N)⁻¹ * (z i : ℝ)) ∈ appendixAHalfOpenCube d m := by
  rw [← iUnion_appendixALatticeCell d m N]
  exact Set.mem_iUnion₂.mpr ⟨z, hz, center_mem_appendixALatticeCell (by positivity) z⟩

/-- A point in a cell is within half the mesh in the sup norm of its center. -/
theorem dist_le_half_of_mem_appendixALatticeCell {d : ℕ} {h : ℝ} (hh : 0 < h)
    (z : Vertex d) {x : Point d} (hx : x ∈ appendixALatticeCell h z) :
    dist x (fun i => h * (z i : ℝ)) ≤ h / 2 := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith [(hx i).1, (hx i).2]

/-- The physical integral is the sum of cell integrals for a cellwise integrable function. -/
theorem integral_appendixACube_eq_sum_latticeCells (d m N : ℕ) (f : Point d → ℝ)
    (hf : ∀ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
      IntegrableOn f (appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z)) :
    (∫ x in appendixACube d m, f x) =
      ∑ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
        ∫ x in appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z, f x := by
  rw [setIntegral_congr_set (appendixACube_ae_eq_iUnion_latticeCell d m N)]
  apply integral_biUnion_finset
  · intro z hz
    exact measurableSet_appendixALatticeCell _ z
  · intro z hz w hw hzw
    exact disjoint_appendixALatticeCell (by positivity) hzw
  · exact hf

end
end PercolationClusterHomogenization.Continuum
