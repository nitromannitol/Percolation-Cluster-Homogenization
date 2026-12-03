import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeCells

/-!
# Cover by centered lattice cells

A centered lattice cube supplies a partition of the corresponding physical cube.
-/

open MeasureTheory Set LatticeProb.Percolation Rigidity.Percolation

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- The centered integer intervals with radius `r` cover the corresponding half-open interval. -/
theorem appendixA_integer_interval_partition (r : ℤ) (t : ℝ) :
    (-(r : ℝ) - 1 / 2 ≤ t ∧ t < (r : ℝ) + 1 / 2) ↔
      ∃ z : ℤ, -r ≤ z ∧ z ≤ r ∧ (z : ℝ) - 1 / 2 ≤ t ∧ t < (z : ℝ) + 1 / 2 := by
  constructor
  · rintro ⟨hl, hu⟩
    let z : ℤ := ⌊t + 1 / 2⌋
    have hz1 : (z : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hz2 : t + 1 / 2 < (z : ℝ) + 1 := Int.lt_floor_add_one _
    have hlow : -r ≤ z := by
      apply Int.le_floor.mpr
      push_cast
      linarith
    have hhigh : z ≤ r := by
      have hh : (z : ℝ) < (r : ℝ) + 1 := by linarith
      have hh' : z < r + 1 := by exact_mod_cast hh
      omega
    exact ⟨z, hlow, hhigh, by linarith, by linarith⟩
  · rintro ⟨z, hl, hu, hz1, hz2⟩
    have hl' : -(r : ℝ) ≤ (z : ℝ) := by exact_mod_cast hl
    have hu' : (z : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu
    constructor <;> linarith

/-- The half-open mesh cells indexed by an integer box cover its physical box exactly. -/
theorem appendixA_lattice_box_partition {d : ℕ} (r : ℤ) {h : ℝ} (hh : 0 < h)
    (x : Point d) :
    (∀ i, -h * ((r : ℝ) + 1 / 2) ≤ x i ∧ x i < h * ((r : ℝ) + 1 / 2)) ↔
      ∃ z : Vertex d, (∀ i, -r ≤ z i ∧ z i ≤ r) ∧ x ∈ appendixALatticeCell h z := by
  constructor
  · intro hx
    have hi (i : Fin d) : ∃ z : ℤ, -r ≤ z ∧ z ≤ r ∧
        (z : ℝ) - 1 / 2 ≤ x i / h ∧ x i / h < (z : ℝ) + 1 / 2 := by
      apply (appendixA_integer_interval_partition r (x i / h)).1
      constructor
      · apply (le_div_iff₀ hh).2
        nlinarith [(hx i).1]
      · apply (div_lt_iff₀ hh).2
        nlinarith [(hx i).2]
    choose z hz using hi
    refine ⟨z, fun i => ⟨(hz i).1, (hz i).2.1⟩, ?_⟩
    intro i
    constructor
    · have := (le_div_iff₀ hh).1 (hz i).2.2.1
      nlinarith
    · have := (div_lt_iff₀ hh).1 (hz i).2.2.2
      nlinarith
  · rintro ⟨z, hz, hx⟩ i
    have hi := (appendixA_integer_interval_partition r (x i / h)).2 ⟨z i, (hz i).1,
      (hz i).2, (le_div_iff₀ hh).2 (by nlinarith [(hx i).1]),
      (div_lt_iff₀ hh).2 (by nlinarith [(hx i).2])⟩
    constructor
    · have := (le_div_iff₀ hh).1 hi.1
      nlinarith
    · have := (div_lt_iff₀ hh).1 hi.2
      nlinarith

/-- The cells indexed by the vertices of the centered lattice cube cover the physical cube. -/
theorem iUnion_appendixALatticeCell (d m N : ℕ) :
    (⋃ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
      appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z) = appendixAHalfOpenCube d m := by
  let U := originCube d (m + N)
  let h : ℝ := ((3 : ℝ) ^ N)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have hside : (2 : ℝ) * (U.radius : ℝ) + 1 = (3 : ℝ) ^ (m + N) := by
    have hs := U.side_eq_two_mul_radius_add_one
    have hu : U.side = (3 : ℤ) ^ (m + N) := rfl
    rw [hu] at hs
    exact_mod_cast hs.symm
  have hsize : h * ((U.radius : ℝ) + 1 / 2) = (3 : ℝ) ^ m / 2 := by
    dsimp [h]
    rw [pow_add] at hside
    have hp : (3 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
    nlinarith
  have hmem (z : Vertex d) : z ∈ U.toIntegerCube.vertices ↔
      ∀ i, -U.radius ≤ z i ∧ z i ≤ U.radius := by
    rw [U.mem_toIntegerCube_vertices, U.mem_vertices_iff_coord]
    simp only [U, originCube, TriadicCube.center, Pi.zero_apply, mul_zero, zero_sub, zero_add]
  ext x
  simp only [Set.mem_iUnion, appendixAHalfOpenCube, Set.mem_setOf_eq, exists_prop]
  change (∃ z, z ∈ U.toIntegerCube.vertices ∧ x ∈ appendixALatticeCell h z) ↔
    ∀ i, -((3 : ℝ) ^ m / 2) ≤ x i ∧ x i < (3 : ℝ) ^ m / 2
  rw [show (∃ z, z ∈ U.toIntegerCube.vertices ∧ x ∈ appendixALatticeCell h z) ↔
    (∀ i, -h * ((U.radius : ℝ) + 1 / 2) ≤ x i ∧
      x i < h * ((U.radius : ℝ) + 1 / 2)) by
    rw [appendixA_lattice_box_partition U.radius hh x]
    simp only [hmem]]
  simp only [neg_mul, hsize]

end
end PercolationClusterHomogenization.Continuum
