import PercolationClusterHomogenization.Proofs.Continuum.AppendixAChildPartition
import PercolationClusterHomogenization.Proofs.Continuum.CubeCellCover

/-!
# Centered lattice cells

The mesh cells centered at lattice vertices are half-open boxes with the
correct Lebesgue volume.
-/

open MeasureTheory Set LatticeProb.Percolation
open scoped BigOperators

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- The half-open cell of mesh `h` centered at the image of a lattice vertex. -/
def appendixALatticeCell {d : ℕ} (h : ℝ) (z : Vertex d) : Set (Point d) :=
  {x | ∀ i, h * ((z i : ℝ) - 1 / 2) ≤ x i ∧ x i < h * ((z i : ℝ) + 1 / 2)}

/-- The physical image of a lattice vertex belongs to its own cell. -/
theorem center_mem_appendixALatticeCell {d : ℕ} {h : ℝ} (hh : 0 < h)
    (z : Vertex d) : (fun i => h * (z i : ℝ)) ∈ appendixALatticeCell h z := by
  intro i
  constructor <;> nlinarith

/-- Every positive-mesh lattice cell has volume `h ^ d`. -/
theorem volume_appendixALatticeCell_toReal {d : ℕ} {h : ℝ} (hh : 0 < h)
    (z : Vertex d) :
    (volume (appendixALatticeCell h z)).toReal = h ^ d := by
  have heq : appendixALatticeCell h z = Set.pi Set.univ (fun i : Fin d =>
      Set.Ico (h * ((z i : ℝ) - 1 / 2)) (h * ((z i : ℝ) + 1 / 2))) := by
    ext x
    simp [appendixALatticeCell]
  rw [heq, Real.volume_pi_Ico_toReal]
  · have he (i : Fin d) : h * ((z i : ℝ) + 1 / 2) -
        h * ((z i : ℝ) - 1 / 2) = h := by ring
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    have : 0 ≤ h := hh.le
    nlinarith

/-- Distinct lattice centers give disjoint positive-mesh cells. -/
theorem disjoint_appendixALatticeCell {d : ℕ} {h : ℝ} (hh : 0 < h)
    {z w : Vertex d} (hzw : z ≠ w) :
    Disjoint (appendixALatticeCell h z) (appendixALatticeCell h w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply hzw
  funext i
  have h1 : ((z i : ℝ) - w i) < 1 := by
    have := (hx i).1
    have := (hy i).2
    nlinarith
  have h2 : (-1 : ℝ) < (z i : ℝ) - w i := by
    have := (hx i).2
    have := (hy i).1
    nlinarith
  have h1' : z i - w i < 1 := by exact_mod_cast h1
  have h2' : -1 < z i - w i := by exact_mod_cast h2
  omega

end
end PercolationClusterHomogenization.Continuum
