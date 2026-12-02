import PercolationClusterHomogenization.Proofs.Cluster.GeneralReachDomination
import PercolationClusterHomogenization.Proofs.Cluster.CoarseNear

/-!
# Near cells from nearby points at a common subscale

Two triadic cells with points at sup-distance at most a common subcell
side contain subcells of that size with neighboring indices.
-/

open LatticeProb.Percolation

namespace Rigidity.Percolation

variable {d : ℕ}

/-- The containing triadic cells are near if their points are within
one side length at a scale contained in both cells. -/
theorem TriadicCube.near_of_abs_sub_le_pow {Q R : TriadicCube d} {k : ℕ}
    (hkQ : k ≤ Q.scale) (hkR : k ≤ R.scale) {x y : Vertex d}
    (hx : x ∈ Q.vertices) (hy : y ∈ R.vertices)
    (hxy : ∀ i, |x i - y i| ≤ (3 : ℤ) ^ k) : Q.Near R := by
  obtain ⟨A, ⟨hA, hxA⟩, _⟩ := TriadicCube.existsUnique_mem d k x
  obtain ⟨B, ⟨hB, hyB⟩, _⟩ := TriadicCube.existsUnique_mem d k y
  have hsideA : A.side = (3 : ℤ) ^ k := by rw [TriadicCube.side, hA]
  have hsideB : B.side = (3 : ℤ) ^ k := by rw [TriadicCube.side, hB]
  have ha := A.side_eq_two_mul_radius_add_one
  have hb := B.side_eq_two_mul_radius_add_one
  rw [hsideA] at ha
  rw [hsideB] at hb
  have hpos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
  have hi (i : Fin d) : |B.index i - A.index i| ≤ 1 := by
    have hxcoord := (A.mem_vertices_iff_coord x).1 hxA i
    have hycoord := (B.mem_vertices_iff_coord y).1 hyB i
    have hclose := abs_le.mp (hxy i)
    have hcent : B.center i - A.center i = (3 : ℤ) ^ k * (B.index i - A.index i) := by
      change B.side * B.index i - A.side * A.index i = _
      rw [hsideA, hsideB]
      ring
    have hbound : -(2 * (3 : ℤ) ^ k) < B.center i - A.center i ∧
        B.center i - A.center i < 2 * (3 : ℤ) ^ k := by constructor <;> omega
    rw [hcent] at hbound
    rw [abs_le]
    constructor
    · by_contra! h
      have h' : B.index i - A.index i ≤ -2 := by omega
      have hmul := mul_le_mul_of_nonneg_left h' hpos.le
      omega
    · by_contra! h
      have h' : 2 ≤ B.index i - A.index i := by omega
      have hmul := mul_le_mul_of_nonneg_left h' hpos.le
      omega
  obtain ⟨u, hu, v, hv, huv⟩ := exists_near_of_index_general (hA.trans hB.symm) hi
  have hAQ := vertices_subset_of_mem_of_scale_le hxA hx (hA ▸ hkQ)
  have hBR := vertices_subset_of_mem_of_scale_le hyB hy (hB ▸ hkR)
  exact ⟨u, hAQ hu, v, hBR hv, huv⟩

end Rigidity.Percolation
