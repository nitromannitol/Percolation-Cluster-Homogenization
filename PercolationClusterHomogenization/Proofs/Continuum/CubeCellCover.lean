import PercolationClusterHomogenization.Proofs.Partition.LambdaScale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The half-open cell cover of the continuum cube

A point of the real triadic cube shifted by a vector in the open half-unit
box belongs to a half-open unit cell whose centre is a lattice vertex of
the same cube.
-/

open LatticeProb.Percolation

namespace Rigidity.Continuum

open Rigidity.Percolation

variable {d : ℕ}

/-- The half-open integer cell containing a point in the open unit enlargement
has its centre in the original triadic cube. -/
theorem exists_latticeCell_of_mem_enlargedCube (U : TriadicCube d)
    (x : EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, (U.center i - U.radius : ℤ) - (1 / 2 : ℝ) < x i ∧
      x i < (U.center i + U.radius : ℤ) + (1 / 2 : ℝ)) :
    ∃ z ∈ U.toIntegerCube.vertices, ∀ i,
      (z i : ℝ) - 1 / 2 < x i ∧ x i ≤ (z i : ℝ) + 1 / 2 := by
  let z : Vertex d := fun i => ⌈x i - (1 / 2 : ℝ)⌉
  have hcell (i : Fin d) : (z i : ℝ) - 1 / 2 < x i ∧ x i ≤ (z i : ℝ) + 1 / 2 := by
    have hlo := Int.ceil_lt_add_one (x i - (1 / 2 : ℝ))
    have hhi := Int.le_ceil (x i - (1 / 2 : ℝ))
    dsimp only [z]
    constructor <;> linarith
  refine ⟨z, (TriadicCube.mem_toIntegerCube_vertices _ _).2 ((U.mem_vertices_iff_coord _).2 ?_),
    hcell⟩
  intro i
  constructor
  · by_contra! hbad
    have hbad' : z i ≤ U.center i - U.radius - 1 := by omega
    have hc : (z i : ℝ) ≤ ↑(U.center i - U.radius) - 1 := by
      exact_mod_cast hbad'
    linarith [(hx i).1, (hcell i).2]
  · change ⌈x i - (1 / 2 : ℝ)⌉ ≤ U.center i + U.radius
    exact Int.ceil_le.mpr (by linarith [(hx i).2])

/-- Every shifted point sampled by a kernel supported in the open half-unit box
uses a cell of the finite lattice datum of the centered triadic cube. -/
theorem exists_latticeCell_of_sub_mem_halfUnitBox (m : ℕ)
    {y t : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i, |y i| ≤ ((3 : ℝ) ^ m - 1) / 2)
    (ht : ∀ i, |t i| < 1 / 2) :
    ∃ z ∈ (originCube d m).toIntegerCube.vertices, ∀ i,
      (z i : ℝ) - 1 / 2 < (y - t) i ∧ (y - t) i ≤ (z i : ℝ) + 1 / 2 := by
  let U := originCube d m
  have hUside : U.side = (3 : ℤ) ^ m := rfl
  have hradius : (2 : ℝ) * (U.radius : ℝ) + 1 = (3 : ℝ) ^ m := by
    have h := U.side_eq_two_mul_radius_add_one
    rw [hUside] at h
    exact_mod_cast h.symm
  apply exists_latticeCell_of_mem_enlargedCube U (y - t)
  intro i
  have hci : U.center i = 0 := rfl
  have hyi := abs_le.mp (hy i)
  have hti := abs_lt.mp (ht i)
  rw [hci, zero_sub, zero_add, Int.cast_neg, PiLp.sub_apply]
  constructor <;> linarith

end Rigidity.Continuum
