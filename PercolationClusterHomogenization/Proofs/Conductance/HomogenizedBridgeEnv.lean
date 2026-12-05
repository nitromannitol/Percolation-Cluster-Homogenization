import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneStatement

/-!
# The bridge between the weighted and the unit homogenized harmonicity

`IsEnvHomogenizedHarmonic h v` (with `ā = envAhom h`) and `IsHomogenizedHarmonic p v` (with the
unit matrix `ā = cubeAhom p`) are the same weak equation with two matrices. The equation depends
on the matrix through the integral `∫_U ∑_i w_i (ā ∇v)_i`, so it is unchanged when the matrix is
replaced by another one that is a nonzero multiple of the identity:

* `integral_homogenized_scalar`: for `A = σ I`, the integral is `σ ∫_U ∑_i w_i ∂_i v`;
* `isEnvHomogenizedHarmonic_iff`: if `envAhom h = σ I` and `cubeAhom p = σ' I` with `σ, σ' ≠ 0`
  (in particular for `σ, σ' > 0`, the case of Theorem 1), then
  `IsEnvHomogenizedHarmonic h v ↔ IsHomogenizedHarmonic p v`;
* `isEnvHomogenizedHarmonic_iff_of_eq`: if the two matrices are equal, the two notions agree.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- For `A = σ I` the integrand of the weak equation is `σ` times that of the Laplace form. -/
theorem integral_homogenized_scalar {U : Set (Point d)} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (hA : A = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) (v : WeakW1 U 2) (w : H1Product U) :
    (∫ x in U, ∑ i, (w i.succ) x * ∑ j, A i j * v.grad j x) =
      σ * ∫ x in U, ∑ i, (w i.succ) x * v.grad i x := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **The bridge of the homogenized harmonicity**: if `ā = σ I` for the conductances and `ā = σ' I`
for the unit matrix, with `σ, σ' ≠ 0`, the weak equations agree. -/
theorem isEnvHomogenizedHarmonic_iff [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {prob : unitInterval} {σ σ' : ℝ}
    (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) (hA : envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hB : cubeAhom (d := d) prob = σ' • (1 : Matrix (Fin d) (Fin d) ℝ))
    {U : Set (Point d)} (v : WeakW1 U 2) :
    IsEnvHomogenizedHarmonic h v ↔ IsHomogenizedHarmonic prob v := by
  unfold IsEnvHomogenizedHarmonic IsHomogenizedHarmonic
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [integral_homogenized_scalar _ σ hA, integral_homogenized_scalar _ σ' hB]
  simp only [mul_eq_zero, hσ, hσ', false_or]

/-- If the two homogenized matrices are equal, the two weak equations agree. -/
theorem isEnvHomogenizedHarmonic_iff_of_eq [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {prob : unitInterval}
    (hA : envAhom h = cubeAhom (d := d) prob) {U : Set (Point d)} (v : WeakW1 U 2) :
    IsEnvHomogenizedHarmonic h v ↔ IsHomogenizedHarmonic prob v := by
  unfold IsEnvHomogenizedHarmonic IsHomogenizedHarmonic
  rw [hA]

end Rigidity.Conductance
