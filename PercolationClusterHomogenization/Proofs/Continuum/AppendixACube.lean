import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Physical cubes in the continuum multiscale inequality

The open cubes here have side `3^m`, including at scale zero. Their normalization
is their Lebesgue volume.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

/-- The centered physical cube of side `3^m`. -/
def appendixACube (d m : ℕ) : Set (Point d) :=
  {x | ∀ i, |x i| < (3 : ℝ) ^ m / 2}

/-- Dilation by `3^n` maps the scale `m` cube exactly to scale `n + m`. -/
theorem preimage_appendixACube_dilation (d n m : ℕ) :
    (fun x : Point d => fun i => (3 : ℝ) ^ n * x i) ⁻¹' appendixACube d (n + m) =
      appendixACube d m := by
  ext x
  simp only [Set.mem_preimage, appendixACube, Set.mem_setOf_eq, abs_mul,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 3) n), pow_add]
  have hp : 0 < (3 : ℝ) ^ n := pow_pos (by norm_num) n
  apply forall_congr'
  intro i
  rw [show (3 : ℝ) ^ n * (3 : ℝ) ^ m / 2 =
    (3 : ℝ) ^ n * ((3 : ℝ) ^ m / 2) by ring]
  exact mul_lt_mul_iff_right₀ hp

/-- The Lebesgue volume is the physical normalization `3^(d*m)`. -/
theorem volume_appendixACube (d m : ℕ) :
    volume (appendixACube d m) = cubeNormalization d m := by
  have heq : appendixACube d m =
      Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-((3 : ℝ) ^ m / 2)) ((3 : ℝ) ^ m / 2)) := by
    ext x
    simp only [appendixACube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ioo, abs_lt]
  rw [heq, Real.volume_pi_Ioo]
  simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h : (3 : ℝ) ^ m / 2 + (3 : ℝ) ^ m / 2 = (3 : ℝ) ^ m := by ring
  rw [h, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, cubeNormalization,
    ← pow_mul, Nat.mul_comm]

end PercolationClusterHomogenization.Continuum
