import PercolationClusterHomogenization.Proofs.Continuum.TriadicInteriorScale
import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates

/-!
# The physical margin of the inner triadic cube

The distance to the boundary is measured in the coordinate maximum metric.
-/

namespace PercolationClusterHomogenization.Continuum

open Set
open scoped ENNReal

/-- The source inner cube lies at least `(3^l - 1)/2` from the boundary of the
open real cube associated with the lattice cube. -/
theorem triadic_inner_margin_le_boundaryDistance {d l m : ℕ} [Nonempty (Fin d)]
    (hlm : l < m) :
    ((3 : ℝ) ^ l - 1) / 2 ≤
      cubeBoundaryDistance
        (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
        (openCube (fun _ : Fin d => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2))
          ((3 : ℝ) ^ m - (3 : ℝ) ^ l)) := by
  let R : ℝ := ((3 : ℝ) ^ m - 1) / 2
  let r : ℝ := ((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2
  let Q := triadicOpenCube m (fun _ : Fin d => -R)
  let I := openCube (fun _ : Fin d => -r) (2 * r)
  have hm : 0 < m := by omega
  have hp : (3 : ℝ) ^ l < (3 : ℝ) ^ m :=
    pow_lt_pow_right₀ (by norm_num) hlm
  have hr : 0 < r := by dsimp [r]; linarith
  have hR : 0 ≤ R := by dsimp [R]; have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := m); linarith
  have hzero : (0 : Point d) ∈ I := by
    intro i
    dsimp [I]
    constructor <;> linarith
  let i : Fin d := Classical.arbitrary _
  let y : Point d := fun _ => R
  have hy : y ∈ frontier Q := by
    have hfront := frontier_centered_triadicOpenCube (d := d) hm
    change y ∈ frontier (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
    rw [hfront]
    constructor
    · intro j
      simpa only [y, abs_of_nonneg hR] using (le_rfl : R ≤ R)
    · refine ⟨i, ?_⟩
      change |R| = R
      exact abs_of_nonneg hR
  have hres : R - r ≤ cubeBoundaryDistance Q I := by
    unfold cubeBoundaryDistance
    apply le_csInf
    · exact ⟨dist (0 : Point d) y, 0, hzero, y, hy, rfl⟩
    · rintro _ ⟨x, hx, z, hz, rfl⟩
      have hxabs (j : Fin d) : |x j| < r := by
        have h := hx j
        dsimp [I, openCube] at h
        rw [abs_lt]
        constructor <;> linarith
      have hz' : (∀ j, |z j| ≤ R) ∧ ∃ j, |z j| = R := by
        have h := hz
        change z ∈ frontier (triadicOpenCube m
          (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) at h
        rw [frontier_centered_triadicOpenCube hm] at h
        exact h
      obtain ⟨j, hj⟩ := hz'.2
      have hxy := dist_le_pi_dist x z j
      rw [Real.dist_eq] at hxy
      have habs := abs_sub_abs_le_abs_sub (z j) (x j)
      rw [abs_sub_comm] at habs
      linarith [hxabs j]
  have hfactor : ((3 : ℝ) ^ l - 1) / 2 = R - r := by dsimp [R, r]; ring
  have hside : (3 : ℝ) ^ m - (3 : ℝ) ^ l = 2 * r := by dsimp [r]; ring
  have hI : openCube (fun _ : Fin d => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2))
      ((3 : ℝ) ^ m - (3 : ℝ) ^ l) = I := by
    dsimp only [I]
    congr 1
  rw [hfactor, hI]
  exact hres

/-- The boundary margin controls the paper's factor `3^l` for positive inner scale. -/
theorem triadic_scale_le_three_mul_boundaryDistance {d l m : ℕ} [Nonempty (Fin d)]
    (hl : 1 ≤ l) (hlm : l < m) :
    (3 : ℝ) ^ l ≤ 3 * cubeBoundaryDistance
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
      (openCube (fun _ : Fin d => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2))
        ((3 : ℝ) ^ m - (3 : ℝ) ^ l)) := by
  have h := triadic_inner_margin_le_boundaryDistance (d := d) hlm
  have hscale := (triadic_inner_scale_bounds hl hlm).1
  linarith

/-- A boundary-distance estimate transfers to the paper's factor `3^l`. -/
theorem triadic_scale_mul_le_of_boundaryDistance_mul_le {d l m : ℕ} [Nonempty (Fin d)]
    (hl : 1 ≤ l) (hlm : l < m) {X Y : ℝ≥0∞}
    (h : ENNReal.ofReal (cubeBoundaryDistance
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
      (openCube (fun _ : Fin d => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2))
        ((3 : ℝ) ^ m - (3 : ℝ) ^ l))) * X ≤ Y) :
    ENNReal.ofReal ((3 : ℝ) ^ l) * X ≤ 3 * Y := by
  have hs := triadic_scale_le_three_mul_boundaryDistance (d := d) hl hlm
  have hs' : ENNReal.ofReal ((3 : ℝ) ^ l) ≤
      3 * ENNReal.ofReal (cubeBoundaryDistance
        (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
        (openCube (fun _ : Fin d => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2))
          ((3 : ℝ) ^ m - (3 : ℝ) ^ l))) := by
    calc
      _ ≤ ENNReal.ofReal (3 * cubeBoundaryDistance
          (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
          (openCube (fun _ : Fin d => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2))
            ((3 : ℝ) ^ m - (3 : ℝ) ^ l))) := ENNReal.ofReal_le_ofReal hs
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc
    _ ≤ (3 * _) * X := mul_le_mul_left hs' X
    _ = 3 * (_ * X) := by rw [mul_assoc]
    _ ≤ 3 * Y := mul_le_mul_right h 3

end PercolationClusterHomogenization.Continuum
