import PercolationClusterHomogenization.Proofs.Regularity.ContinuumPolynomialNorm
import PercolationClusterHomogenization.Proofs.Regularity.ClusterPolynomialSampling
import PercolationClusterHomogenization.Proofs.Regularity.CorrectorSublinearFromRegularity

/-!
# Comparing cluster and continuum norms of polynomials

At a sufficiently large scale, polynomial sample values on the cluster control the continuum
coefficient norm. In the other direction the continuum coefficient norm bounds every value on
the lattice ball.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- A coordinate polynomial evaluated at lattice vertices of a component. -/
noncomputable def restrictContinuumPolynomial {ω : Configuration d} (C : OpenComponent ω)
    (p : MvPolynomial (Fin d) ℝ) : C → ℝ :=
  fun x => eval (fun i => (x.val i : ℝ)) p

private theorem rescaled_eval_eq_tensorPolynomialEval (k : ℕ) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ k) {R : ℝ} (hR : 0 < R) (x : Fin d → ℝ) :
    tensorPolynomialEval (continuumScaledCoefficients k p R) (fun i => x i / R) = eval x p := by
  have he : (fun i => R * (x i / R)) = x := by
    funext i
    field_simp
  unfold continuumScaledCoefficients
  rw [tensorPolynomialEval_rescaled_coeff (k := k) p
    (fun i => (degreeOf_le_totalDegree p i).trans hp) R, he]

/-- Values on the box of radius `R` are bounded by the rescaled coefficient norm. -/
private theorem abs_eval_le_of_continuumScaledCoefficients (k : ℕ)
    (p : MvPolynomial (Fin d) ℝ) (hp : p.totalDegree ≤ k)
    {R : ℝ} (hR : 0 < R) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ R) :
    |eval x p| ≤ (Fintype.card (Fin d → Fin (k + 1)) : ℝ) * ‖continuumScaledCoefficients k p R‖ := by
  classical
  let c := continuumScaledCoefficients k p R
  rw [← rescaled_eval_eq_tensorPolynomialEval k p hp hR x, tensorPolynomialEval]
  calc
    _ ≤ ∑ a : Fin d → Fin (k + 1), |c a * ∏ i, (x i / R) ^ (a i : ℕ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d → Fin (k + 1), ‖c‖ := by
      apply sum_le_sum
      intro a _
      rw [abs_mul, Finset.abs_prod]
      have hprod : (∏ i, |(x i / R) ^ (a i : ℕ)|) ≤ 1 := by
        apply prod_le_one
        · intro i _
          exact abs_nonneg _
        · intro i _
          rw [abs_pow, abs_div, abs_of_pos hR]
          exact pow_le_one₀ (div_nonneg (abs_nonneg _) hR.le) ((div_le_one hR).2 (hx i))
      have hc : |c a| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c a
      exact (mul_le_mul hc hprod (by positivity) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp [c]

/-- The normalized continuum norm controls a polynomial on every sufficiently large cluster
ball, without a density hypothesis. -/
theorem exists_clusterBallVolumeL2_restrictContinuumPolynomial_le [NeZero d] (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ω : Configuration d} (C : OpenComponent ω)
      (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ k → ∀ R : ℝ, 1 ≤ R →
        clusterBallVolumeL2 C R (restrictContinuumPolynomial C p) ≤
        K * continuumBallSeminorm 0 R (continuumPolynomial p) := by
  obtain ⟨K, hK, hCoef⟩ := exists_continuumScaledCoefficients_le (d := d) k
  let n : ℝ := Fintype.card (Fin d → Fin (k + 1))
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨5 ^ d * n * K, by positivity, ?_⟩
  intro ω C p hp R hR
  have hR₀ := zero_lt_one.trans_le hR
  have hBall := componentBallL2_le_of_abs_le C 0 R (by positivity : 0 ≤ n * ‖continuumScaledCoefficients k p R‖)
    (show ∀ x ∈ componentEuclideanBall C 0 R, |restrictContinuumPolynomial C p x| ≤
      n * ‖continuumScaledCoefficients k p R‖ from fun x hx =>
        abs_eval_le_of_continuumScaledCoefficients k p hp hR₀ _ (abs_coord_le_of_mem_componentEuclideanBall C hx))
  calc
    _ ≤ 5 ^ d * componentBallL2 C 0 R (restrictContinuumPolynomial C p) :=
      clusterBallVolumeL2_le_five_pow C hR _
    _ ≤ 5 ^ d * (n * ‖continuumScaledCoefficients k p R‖) :=
      mul_le_mul_of_nonneg_left hBall (by positivity)
    _ ≤ 5 ^ d * (n * (K * continuumBallSeminorm 0 R (continuumPolynomial p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCoef p hp R hR₀) hn.le) (by positivity)
    _ = _ := by ring

/-- A lower bound on the mass of the sampling cubes and the cluster ball gives the opposite
polynomial norm comparison. -/
theorem exists_continuumBallSeminorm_polynomial_le_clusterBallVolumeL2 (d k : ℕ)
    {κ κ₀ : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) :
    ∃ B K : ℝ, 1 ≤ B ∧ 0 < K ∧ ∀ {ω : Configuration d} (C : OpenComponent ω) {M R : ℝ},
      B * max M 1 ≤ R →
      κ₀ * R ^ d ≤ (componentEuclideanBall C 0 R).card →
      (∀ (m : ℕ) (j : Vertex d), M ≤ (3 : ℝ) ^ m →
        (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
          (latticeEuclideanEmbedding 0) < ((3 : ℝ) ^ m) ^ 2) →
        κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C 0 (((3 : ℝ) ^ m) ^ 2) m j).card) →
      ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ k →
        continuumBallSeminorm 0 R (continuumPolynomial p) ≤
          K * clusterBallVolumeL2 C R (restrictContinuumPolynomial C p) := by
  obtain ⟨B, J, hB, hJ, hSample⟩ := exists_tensorPolynomialEval_le_componentBallL2 d k
  let n : ℝ := Fintype.card (Fin d → Fin (k + 1))
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨B, n * (J / Real.sqrt κ) * Real.sqrt (1 / κ₀), hB, by positivity, ?_⟩
  intro ω C M R hR0 hcard hcube p hp
  have hR : 0 < R := (zero_lt_one.trans_le hB).trans_le
    ((le_mul_of_one_le_right (zero_le_one.trans hB) (le_max_right M 1)).trans hR0)
  have hs := hSample C hκ hR0 hcube (continuumScaledCoefficients k p R)
  have he : (fun x : C => tensorPolynomialEval (continuumScaledCoefficients k p R)
      (fun i => (x.val i : ℝ) / R)) = restrictContinuumPolynomial C p :=
    funext fun x => rescaled_eval_eq_tensorPolynomialEval k p hp hR (fun i => (x.val i : ℝ))
  rw [he] at hs
  have hs' : ‖continuumScaledCoefficients k p R‖ ≤ J / Real.sqrt κ *
      componentBallL2 C 0 R (restrictContinuumPolynomial C p) := hs
  calc
    _ ≤ n * ‖continuumScaledCoefficients k p R‖ := continuumBallSeminorm_polynomial_le k p hp hR
    _ ≤ n * (J / Real.sqrt κ * componentBallL2 C 0 R (restrictContinuumPolynomial C p)) :=
      mul_le_mul_of_nonneg_left hs' hn.le
    _ ≤ n * (J / Real.sqrt κ * (Real.sqrt (1 / κ₀) *
        clusterBallVolumeL2 C R (restrictContinuumPolynomial C p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (componentBallL2_le_of_card_pow C hR hκ₀ hcard _) (by positivity)) hn.le
    _ = _ := by ring

end Rigidity.Proofs.Regularity
