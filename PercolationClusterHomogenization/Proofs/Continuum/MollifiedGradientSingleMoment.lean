import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientMoment

/-!
# One partition moment for the mollified gradient

One sufficiently high moment controls the two partition moments needed for
the normalized gradient estimate throughout the exponent interval.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped Classical

namespace Rigidity.Continuum

variable {d m : ℕ} {ω : Configuration d}

/-- One partition moment gives the gradient estimate for every exponent in the
interval of Lemma 6.4. -/
theorem normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {p H : ℝ} (hp : 2 < p) (hH : 1 ≤ H)
    (hmoment : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^
        (((p + 2) / 2) * d * (p / (p - (p + 2) / 2)) + d)) /
          ((3 : ℝ) ^ m) ^ d ≤ H)
    {s : ℝ} (hs : 2 ≤ s) (hsq : s ≤ (p + 2) / 2) :
    let D := (originCube d m).toIntegerCube.vertices
    let w := cellMollification D (cubeDatum hd hP m hU u) ρ.toFun
    IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
      ((∫ y in closedCube m, ‖gradient w y‖ ^ s) / ((3 : ℝ) ^ m) ^ d) ^ (1 / s) ≤
        (ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) * (3 : ℝ) ^ d *
          (2 * (2 * (d : ℝ)) ^ (s - 1)) * cubeDatumConst d s p H) ^ (1 / s) *
            cubeGradNorm ω m p u := by
  let q := (p + 2) / 2
  have hq : q < p := by dsimp [q]; linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by linarith
  have hsp : s < p := hsq.trans_lt hq
  have hrat : 0 ≤ p / (p - s) := div_nonneg hp0.le (sub_nonneg.mpr hsp.le)
  have hτ2 : s * d * (p / (p - s)) + d ≤ q * d * (p / (p - q)) + d := by
    refine add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_left hp0.le (sub_pos.mpr hq) (sub_le_sub_left hsq p))
      hrat (by positivity)) le_rfl
  have hτ3 : (s * d - 1) * (p / (p - s)) ≤ q * d * (p / (p - q)) + d :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hrat).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg d)).trans hτ2)
  have hV : 0 ≤ ((3 : ℝ) ^ m) ^ d := by positivity
  have h3 : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ ((s * d - 1) * (p / (p - s)))) /
        ((3 : ℝ) ^ m) ^ d ≤ H := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hV).trans hmoment
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hτ3
  have h2 : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ ((s * d) * (p / (p - s)) + d)) /
        ((3 : ℝ) ^ m) ^ d ≤ H := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hV).trans hmoment
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hτ2
  exact normalized_gradient_mollifiedCubeDatum_le hd hP hU u ρ (by linarith) hsp hH h3 h2

end Rigidity.Continuum
