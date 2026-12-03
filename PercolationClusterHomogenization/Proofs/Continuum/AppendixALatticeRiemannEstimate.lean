import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeIntegral

/-!
# Cellwise Riemann-sum estimates

Oscillation on each mesh cell bounds the difference between the lattice sum
and the integral over the physical cube.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation
open scoped BigOperators

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- The cellwise oscillation bounds the error in replacing an integral by its center value. -/
theorem abs_center_mul_volume_sub_integral_le {d : ℕ} {h ε : ℝ} (hh : 0 < h)
    (z : Vertex d) (f : Point d → ℝ) (hf : IntegrableOn f (appendixALatticeCell h z))
    (he : ∀ x ∈ appendixALatticeCell h z, |f (fun i => h * (z i : ℝ)) - f x| ≤ ε) :
    |h ^ d * f (fun i => h * (z i : ℝ)) -
      ∫ x in appendixALatticeCell h z, f x| ≤ ε * h ^ d := by
  have hv := volume_appendixALatticeCell_toReal hh z
  have hm : volume (appendixALatticeCell h z) < ⊤ := by
    apply (ENNReal.toReal_pos_iff.mp ?_).2
    rw [hv]
    positivity
  have hc : IntegrableOn (fun _ : Point d => f (fun i => h * (z i : ℝ)))
      (appendixALatticeCell h z) := integrableOn_const hm.ne
  have heq : h ^ d * f (fun i => h * (z i : ℝ)) -
      ∫ x in appendixALatticeCell h z, f x =
      ∫ x in appendixALatticeCell h z, (f (fun i => h * (z i : ℝ)) - f x) := by
    rw [integral_sub hc hf, setIntegral_const]
    simp only [Measure.real, hv, smul_eq_mul]
  rw [heq, ← Real.norm_eq_abs]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := appendixALatticeCell h z) (f := fun x => f (fun i => h * (z i : ℝ)) - f x)
    (C := ε) hm (fun x hx => by
    simpa only [Real.norm_eq_abs] using he x hx)
  simpa only [Measure.real, hv] using hb

/-- The sum of cell oscillation errors has the physical cube's exact volume factor. -/
theorem abs_lattice_sum_sub_integral_le (d m N : ℕ) (f : Point d → ℝ) (ε : ℝ)
    (hf : ∀ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
      IntegrableOn f (appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z))
    (he : ∀ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
      ∀ x ∈ appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z,
        |f (fun i => ((3 : ℝ) ^ N)⁻¹ * (z i : ℝ)) - f x| ≤ ε) :
    |(((3 : ℝ) ^ N)⁻¹) ^ d *
      (∑ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
        f (fun i => ((3 : ℝ) ^ N)⁻¹ * (z i : ℝ))) -
      ∫ x in appendixACube d m, f x| ≤ ε * (volume (appendixACube d m)).toReal := by
  let s := (originCube d (m + N)).toIntegerCube.vertices
  let h : ℝ := ((3 : ℝ) ^ N)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  change |h ^ d * (∑ z ∈ s, f (fun i => h * (z i : ℝ))) -
      ∫ x in appendixACube d m, f x| ≤ ε * (volume (appendixACube d m)).toReal
  rw [integral_appendixACube_eq_sum_latticeCells d m N f hf, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ s, |h ^ d * f (fun i => h * (z i : ℝ)) -
        ∫ x in appendixALatticeCell h z, f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ s, ε * h ^ d := by
      apply Finset.sum_le_sum
      intro z hz
      exact abs_center_mul_volume_sub_integral_le hh z f (hf z hz) (he z hz)
    _ = ε * (volume (appendixACube d m)).toReal := by
      have hn := appendixALatticeCell_volume_mul_card d m N (0 : Vertex d)
      rw [volume_appendixALatticeCell_toReal (by positivity)] at hn
      change h ^ d * (s.card : ℝ) = _ at hn
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← hn]
      ring

end
end PercolationClusterHomogenization.Continuum
