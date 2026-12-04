import PercolationClusterHomogenization.Proofs.Continuum.TriadicInteriorCube
import PercolationClusterHomogenization.Proofs.Continuum.TriadicInteriorDistance

/-!
# Interior Hessian estimate on the paper's inner cube

A boundary-distance estimate specializes to the inner triadic cube and the
factor `3^l`, keeping the outer lattice normalization.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- Specialization of a boundary-distance Hessian bound to the inner triadic cube. -/
theorem triadic_inner_hessian_bound {d l m : ℕ} [Nonempty (Fin d)]
    (hl : 1 ≤ l) (hlm : l < m)
    (v : WeakW1 (triadicOpenCube m
      (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) 2) (B : ℝ≥0∞)
    (hest : ∀ (innerCorner : Point d) (side : ℝ), 0 < side →
      IsCompact (closure (openCube innerCorner side)) →
      closure (openCube innerCorner side) ⊆ triadicOpenCube m
        (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) →
      ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
        w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
        (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
        ENNReal.ofReal (cubeBoundaryDistance (triadicOpenCube m
          (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) (openCube innerCorner side)) *
            normalizedPower m (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤ B) :
    let innerCorner : Point d := fun _ => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2)
    let side : ℝ := (3 : ℝ) ^ m - (3 : ℝ) ^ l
    ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
      w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
      (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
      ENNReal.ofReal ((3 : ℝ) ^ l) *
        normalizedPower m (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤ 3 * B := by
  dsimp only
  let side : ℝ := (3 : ℝ) ^ m - (3 : ℝ) ^ l
  let corner : Point d := fun _ => -(side / 2)
  have hsideeq : 2 * (side / 2) = side := by ring
  have hgeom := triadic_inner_cube_compact_subset (d := d) hl hlm
  change 0 < 2 * (side / 2) ∧ IsCompact (closure (openCube corner (2 * (side / 2)))) ∧
    closure (openCube corner (2 * (side / 2))) ⊆ triadicOpenCube m
      (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) at hgeom
  rw [hsideeq] at hgeom
  obtain ⟨w, h, hv, hg, hb⟩ := hest corner side hgeom.1 hgeom.2.1 hgeom.2.2
  refine ⟨w, h, hv, hg, ?_⟩
  exact triadic_scale_mul_le_of_boundaryDistance_mul_le hl hlm hb

end PercolationClusterHomogenization.Continuum
