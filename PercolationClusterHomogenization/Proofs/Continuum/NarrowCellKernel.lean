import PercolationClusterHomogenization.Proofs.Continuum.CellMollification

/-!
# A narrow cell kernel

The normalized bump of radius `1/8` is a cell kernel. The mollification of a finite lattice
datum by it is constant, equal to the datum at `z`, on the box of half-width `1/4` about every
lattice point `z` of the datum's index set: the kernel only samples the cell of `z` there.
-/

open MeasureTheory Set LatticeProb.Percolation
open scoped ContDiff

namespace Rigidity.Continuum

noncomputable section

variable {d : ℕ}

/-- The bump of outer radius `1/8` about the origin. -/
def narrowBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

theorem norm_le_of_mem_tsupport_narrowBump {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ tsupport ((narrowBump d).normed volume)) : ‖x‖ ≤ 1 / 8 := by
  rw [(narrowBump d).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hx
  exact hx

/-- A cell kernel supported in the Euclidean ball of radius `1/8`. -/
def narrowCellKernel (d : ℕ) : CellKernel d where
  toFun := (narrowBump d).normed volume
  smooth := (narrowBump d).contDiff_normed
  compactSupport := (narrowBump d).hasCompactSupport_normed
  nonneg := (narrowBump d).nonneg_normed
  tsupport_subset := by
    intro x hx i
    have h1 := norm_le_of_mem_tsupport_narrowBump hx
    have h2 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h2
    linarith
  integral_one := (narrowBump d).integral_normed

/-- The narrow mollification equals the datum at `z` on the box of half-width `1/4` about `z`. -/
theorem cellMollification_narrow_eq {D : Finset (Vertex d)} (f : Vertex d → ℝ) {z : Vertex d}
    (hz : z ∈ D) {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ i, |y i - (z i : ℝ)| ≤ 1 / 4) :
    cellMollification D f (narrowCellKernel d).toFun y = f z := by
  have hpt : ∀ x, cellExtension D f x * (narrowCellKernel d).toFun (y - x) =
      f z * (narrowCellKernel d).toFun (y - x) := by
    intro x
    by_cases hρ : (narrowCellKernel d).toFun (y - x) = 0
    · rw [hρ, mul_zero, mul_zero]
    · have hsupp : y - x ∈ tsupport ((narrowBump d).normed volume) := subset_tsupport _ hρ
      have hn := norm_le_of_mem_tsupport_narrowBump hsupp
      have hcell : x ∈ unitCell z := by
        intro i
        have h1 : ‖(y - x) i‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
        have h2 := abs_le.mp (hy i)
        have h3 := abs_le.mp (h1.trans hn)
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      rw [cellExtension_eq_of_mem D f hz hcell]
  unfold cellMollification
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_left_eq_self, (narrowCellKernel d).integral_one, mul_one]

/-- The narrow mollification in coordinate space equals the datum at `z` on the box of
half-width `1/4` about `z`. -/
theorem cellMollification_narrow_comp_eq {D : Finset (Vertex d)} (f : Vertex d → ℝ)
    {z : Vertex d} (hz : z ∈ D) {q : Fin d → ℝ} (hq : ∀ i, |q i - (z i : ℝ)| ≤ 1 / 4) :
    (cellMollification D f (narrowCellKernel d).toFun ∘
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm) q = f z := by
  refine cellMollification_narrow_eq f hz fun i => ?_
  simpa using hq i

end

end Rigidity.Continuum
