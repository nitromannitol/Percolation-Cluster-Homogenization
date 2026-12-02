import PercolationClusterHomogenization.Proofs.Continuum.CellMollification

/-!
# Weights of the half-open-cell mollification

A kernel integrated over each unit cell gives nonnegative weights of total mass one.
Under a donor-cell covering condition the weights form a finite partition of unity.
-/

open MeasureTheory Set
open scoped Convolution
open LatticeProb.Percolation

namespace Rigidity.Continuum

variable {d : ℕ}

/-- The contribution of one half-open cell to the convolution at a point. -/
noncomputable def cellKernelWeight (z : Vertex d) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in unitCell z, ρ (y - x)

/-- Every point contributing to the convolution belongs to a unique indexed cell. -/
def DonorCellCover (D : Finset (Vertex d)) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x, ρ (y - x) ≠ 0 → ∃! z, z ∈ D ∧ x ∈ unitCell z

/-- Existence of an indexed donor cell implies uniqueness for half-open cells. -/
theorem donorCellCover_of_exists (D : Finset (Vertex d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (h : ∀ x, ρ (y - x) ≠ 0 → ∃ z ∈ D, x ∈ unitCell z) : DonorCellCover D ρ y := by
  intro x hx
  obtain ⟨z, hz, hcell⟩ := h x hx
  exact ⟨z, ⟨hz, hcell⟩, fun w hw => unitCell_eq_of_mem hw.2 hcell⟩

/-- Each cell weight is nonnegative when the kernel is nonnegative. -/
theorem cellKernelWeight_nonneg (z : Vertex d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cellKernelWeight z ρ y := by
  exact integral_nonneg fun x => hρ (y - x)

/-- The cell weight is the convolution of the cell indicator with the kernel. -/
theorem cellKernelWeight_eq_convolution (z : Vertex d) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    cellKernelWeight z ρ =
      (unitCell z).indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := by
  funext y
  unfold cellKernelWeight convolution
  rw [← integral_indicator (measurableSet_unitCell z)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ unitCell z <;> simp [hx]

/-- Compactly supported continuous kernels have integrable cell weights. -/
theorem integrable_cellKernelWeight (z : Vertex d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) : Integrable (cellKernelWeight z ρ) := by
  rw [cellKernelWeight_eq_convolution]
  have hi : Integrable ((unitCell z).indicator (fun _ => (1 : ℝ))) := by
    rw [integrable_indicator_iff (measurableSet_unitCell z)]
    exact integrableOn_const (by rw [volume_unitCell z]; exact ENNReal.one_ne_top)
  exact Integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hi
    (hρ.integrable_of_hasCompactSupport hc)

/-- Cell weights are integrable on any measurable restriction of volume. -/
theorem integrableOn_cellKernelWeight (z : Vertex d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    IntegrableOn (cellKernelWeight z ρ) Q :=
  (integrable_cellKernelWeight z hρ hc).integrableOn

/-- A normalized kernel gives a cell weight with integral one over the whole space. -/
theorem integral_cellKernelWeight (z : Vertex d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hnorm : ∫ x, ρ x = 1) :
    ∫ y, cellKernelWeight z ρ y = 1 := by
  have hi : Integrable ((unitCell z).indicator (fun _ => (1 : ℝ))) := by
    rw [integrable_indicator_iff (measurableSet_unitCell z)]
    exact integrableOn_const (by rw [volume_unitCell z]; exact ENNReal.one_ne_top)
  rw [cellKernelWeight_eq_convolution, integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
    hi (hρ.integrable_of_hasCompactSupport hc)]
  simp only [hnorm]
  rw [integral_indicator_const (1 : ℝ) (measurableSet_unitCell z),
    measureReal_def, volume_unitCell z]
  norm_num

/-- The integral of a nonnegative normalized cell weight over a subset is at most one. -/
theorem setIntegral_cellKernelWeight_le_one (z : Vertex d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hpos : ∀ x, 0 ≤ ρ x) (hnorm : ∫ x, ρ x = 1)
    (Q : Set (EuclideanSpace ℝ (Fin d))) :
    ∫ y in Q, cellKernelWeight z ρ y ≤ 1 := by
  calc
    _ ≤ ∫ y, cellKernelWeight z ρ y := setIntegral_le_integral
      (integrable_cellKernelWeight z hρ hc) (Filter.Eventually.of_forall (cellKernelWeight_nonneg z hpos))
    _ = 1 := integral_cellKernelWeight z hρ hc hnorm

/-- The mollification is the finite weighted sum of the lattice datum. -/
theorem cellMollification_eq_sum_cellKernelWeight (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    cellMollification D f ρ y = ∑ z ∈ D, f z * cellKernelWeight z ρ y := by
  classical
  have ht : Integrable (fun x => ρ (y - x)) :=
    (integrable_comp_sub_left ρ y).2 (hρ.integrable_of_hasCompactSupport hc)
  unfold cellMollification cellExtension
  simp_rw [Finset.sum_mul]
  have hi : ∀ z ∈ D, Integrable (fun x => (unitCell z).indicator (fun _ => f z) x * ρ (y - x)) := by
    intro z _
    have heq : (fun x => (unitCell z).indicator (fun _ => f z) x * ρ (y - x)) =
        (unitCell z).indicator (fun x => f z * ρ (y - x)) := by
      funext x
      by_cases hx : x ∈ unitCell z <;> simp [hx]
    rw [heq]
    exact (ht.const_mul _).indicator (measurableSet_unitCell z)
  rw [integral_finsetSum D hi]
  apply Finset.sum_congr rfl
  intro z _
  have heq : (fun x => (unitCell z).indicator (fun _ => f z) x * ρ (y - x)) =
      (unitCell z).indicator (fun x => f z * ρ (y - x)) := by
    funext x
    by_cases hx : x ∈ unitCell z <;> simp [hx]
  rw [heq, integral_indicator (measurableSet_unitCell z), integral_const_mul]
  rfl

/-- A donor-cell cover makes the cell weights sum to one at the given point. -/
theorem sum_cellKernelWeight_eq_one (D : Finset (Vertex d))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hnorm : ∫ x, ρ x = 1) (y : EuclideanSpace ℝ (Fin d))
    (hcover : DonorCellCover D ρ y) : ∑ z ∈ D, cellKernelWeight z ρ y = 1 := by
  have heq : cellMollification D (fun _ => 1) ρ y = ∫ x, ρ (y - x) := by
    unfold cellMollification
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ρ (y - x) = 0
    · simp [hx]
    · obtain ⟨z, ⟨hz, hcell⟩, _⟩ := hcover x hx
      rw [cellExtension_eq_of_mem D (fun _ => 1) hz hcell, one_mul]
  rw [cellMollification_eq_sum_cellKernelWeight D (fun _ => 1) hρ hc] at heq
  simpa [integral_sub_left_eq_self, hnorm] using heq

/-- A nonnegative weight is at most one at points covered by the indexed cells. -/
theorem cellKernelWeight_le_one (D : Finset (Vertex d)) {z : Vertex d} (hz : z ∈ D)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hpos : ∀ x, 0 ≤ ρ x) (hnorm : ∫ x, ρ x = 1)
    (y : EuclideanSpace ℝ (Fin d)) (hcover : DonorCellCover D ρ y) :
    cellKernelWeight z ρ y ≤ 1 := by
  calc
    cellKernelWeight z ρ y ≤ ∑ w ∈ D, cellKernelWeight w ρ y :=
      Finset.single_le_sum (fun w _ => cellKernelWeight_nonneg w hpos y) hz
    _ = 1 := sum_cellKernelWeight_eq_one D hρ hc hnorm y hcover

end Rigidity.Continuum
