import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeCover
import PercolationClusterHomogenization.Proofs.Multiscale.Cube

/-!
# Normalization of centered lattice cells

The number of cells times the volume of one cell is the volume of the physical cube.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.Multiscale

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- The mesh cells cover the open physical cube up to its boundary faces. -/
theorem appendixACube_ae_eq_iUnion_latticeCell (d m N : ℕ) :
    appendixACube d m =ᵐ[volume]
      ⋃ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
        appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z := by
  rw [iUnion_appendixALatticeCell]
  exact appendixACube_ae_eq_halfOpen d m

/-- The total volume of the cells is the volume of the physical cube. -/
theorem appendixALatticeCell_volume_mul_card (d m N : ℕ) (z : Vertex d) :
    (volume (appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z)).toReal *
      ((originCube d (m + N)).toIntegerCube.vertices.card : ℝ) =
        (volume (appendixACube d m)).toReal := by
  rw [volume_appendixALatticeCell_toReal (by positivity), volume_appendixACube_toReal]
  have hcard : ((originCube d (m + N)).toIntegerCube.vertices.card : ℝ) =
      ((3 : ℝ) ^ (m + N)) ^ d := by
    change ((cube (m + N) (0 : Vertex d)).card : ℝ) = _
    rw [card_cube]
    norm_cast
  rw [hcard, ← mul_pow, pow_add]
  have hn : (3 : ℝ) ^ N ≠ 0 := by positivity
  congr 1
  field_simp

end
end PercolationClusterHomogenization.Continuum
