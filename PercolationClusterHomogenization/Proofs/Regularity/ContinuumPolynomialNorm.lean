import PercolationClusterHomogenization.Proofs.Regularity.TensorPolynomialCoefficients
import PercolationClusterHomogenization.Proofs.Regularity.TensorPolynomialGridPerturbation
import PercolationClusterHomogenization.Proofs.Regularity.PlanarHarmonicRegularityThree
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Coefficient and continuum norms of polynomials

The coefficient norm of a polynomial at a scale is compared with its normalized
square-integrable norm on the corresponding Euclidean ball.
-/

open Finset MeasureTheory Metric MvPolynomial

namespace Rigidity.Proofs.Regularity

variable {d k : ℕ}

/-- A multivariate polynomial as a locally square-integrable function on Euclidean space. -/
noncomputable def continuumPolynomial (p : MvPolynomial (Fin d) ℝ) : locallySqIntegrable d := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (fun i => x i)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have heval : Continuous (fun x : Fin d → ℝ => eval x p) := MvPolynomial.continuous_eval p
  exact ⟨fun x => eval (fun i => x i) p,
    fun z R => memLp_ball_of_continuous (heval.comp hc) z R⟩

@[simp] theorem continuumPolynomial_apply (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (continuumPolynomial p).val x = eval (fun i => x i) p := rfl

/-- Tensor-indexed coefficients after rescaling the variables by `R`. -/
noncomputable def continuumScaledCoefficients (k : ℕ) (p : MvPolynomial (Fin d) ℝ) (R : ℝ) :
    (Fin d → Fin (k + 1)) → ℝ :=
  fun a => coeff (tensorIndexExponent a) p * ∏ i, R ^ (a i : ℕ)

private theorem abs_tensorPolynomialEval_le (c : (Fin d → Fin (k + 1)) → ℝ)
    (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |tensorPolynomialEval c x| ≤ (Fintype.card (Fin d → Fin (k + 1)) : ℝ) * ‖c‖ := by
  classical
  unfold tensorPolynomialEval
  calc
    _ ≤ ∑ a, |c a * ∏ i, x i ^ (a i : ℕ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin d → Fin (k + 1), ‖c‖ := by
      apply sum_le_sum
      intro a _
      rw [abs_mul, Finset.abs_prod]
      have hp : (∏ i, |x i ^ (a i : ℕ)|) ≤ 1 := by
        apply prod_le_one
        · intro i _
          exact abs_nonneg _
        · intro i _
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (hx i)
      have hc : |c a| ≤ ‖c‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm c a
      nlinarith [abs_nonneg (c a), norm_nonneg c]
    _ = _ := by simp

/-- The normalized continuum norm is bounded by the rescaled coefficient norm. -/
theorem continuumBallSeminorm_polynomial_le (k : ℕ) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ k) {R : ℝ} (hR : 0 < R) :
    continuumBallSeminorm 0 R (continuumPolynomial p) ≤
      (Fintype.card (Fin d → Fin (k + 1)) : ℝ) * ‖continuumScaledCoefficients k p R‖ := by
  classical
  have hd : ∀ i : Fin d, p.degreeOf i ≤ k := fun i => (degreeOf_le_totalDegree p i).trans hp
  apply continuumBallSeminorm_le_of_abs_le 0 (by positivity)
  intro x hx
  have hxR : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
  have hx' : ∀ i, |x i / R| ≤ 1 := by
    intro i
    have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact hi.trans hxR.le
  have h := abs_tensorPolynomialEval_le (continuumScaledCoefficients k p R)
    (fun i => x i / R) hx'
  have he : (fun i : Fin d => R * (x i / R)) = fun i => x i := by
    funext i
    field_simp
  rw [show tensorPolynomialEval (continuumScaledCoefficients k p R) (fun i => x i / R) =
      eval (fun i => x i) p by
        unfold continuumScaledCoefficients
        rw [tensorPolynomialEval_rescaled_coeff (k := k) p hd R (fun i => x i / R), he]] at h
  exact h


private theorem exists_interior_tensor_grid (d k : ℕ) :
    ∃ t : Fin (k + 1) → ℝ, Function.Injective t ∧
      ∀ b : Fin d → Fin (k + 1),
        ‖(WithLp.toLp 2 (fun i => t (b i)) : EuclideanSpace ℝ (Fin d))‖ ≤ 1 / 4 := by
  classical
  let v : (Fin d → Fin (k + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun b => WithLp.toLp 2 (fun i => (b i : ℝ))
  let S : ℝ := ∑ b, ‖v b‖
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  let δ : ℝ := 1 / (4 * (S + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let t : Fin (k + 1) → ℝ := fun j => δ * (j : ℝ)
  refine ⟨t, ?_, ?_⟩
  · intro a b hab
    have h : (a : ℝ) = (b : ℝ) := mul_left_cancel₀ hδ.ne' hab
    apply Fin.ext
    exact_mod_cast h
  · intro b
    have hv : ‖v b‖ ≤ S := single_le_sum (fun j _ => norm_nonneg (v j)) (mem_univ b)
    have he : (WithLp.toLp 2 (fun i => t (b i)) : EuclideanSpace ℝ (Fin d)) = δ • v b := by
      ext i
      simp [t, v]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    calc
      _ ≤ δ * S := mul_le_mul_of_nonneg_left hv hδ.le
      _ ≤ 1 / 4 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * (S + 1))]
        nlinarith

private theorem exists_small_value_on_ball [NeZero d] (f : locallySqIntegrable d)
    (z c : EuclideanSpace ℝ (Fin d)) {R s η : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hsub : ball c s ⊆ ball z R) (hη : 0 < η) :
    ∃ x ∈ ball c s, |f.val x| ≤
      (continuumBallSeminorm z R f + η) / Real.sqrt ((s / R) ^ d) := by
  let q := Real.sqrt ((s / R) ^ d)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hn : 0 ≤ continuumBallSeminorm z R f := apply_nonneg (continuumBallSeminorm z R) f
  let M := (continuumBallSeminorm z R f + η) / q
  have hM : 0 ≤ M := by dsimp [M]; positivity
  by_contra h
  push Not at h
  have hl : ∀ x ∈ ball c s, M ≤ |f.val x| := fun x hx => (h x hx).le
  have hb := le_continuumBallSeminorm z measurableSet_ball hsub hM f hl
  rw [ballVolume_ratio z c hR hs] at hb
  change M * q ≤ continuumBallSeminorm z R f at hb
  have he : M * q = continuumBallSeminorm z R f + η := by
    dsimp [M]
    exact div_mul_cancel₀ _ hq.ne'
  linarith


/-- Rescaled coefficients are bounded by the normalized continuum norm on a ball. -/
theorem exists_continuumScaledCoefficients_le [NeZero d] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ k →
      ∀ R : ℝ, 0 < R →
        ‖continuumScaledCoefficients k p R‖ ≤ C * continuumBallSeminorm 0 R (continuumPolynomial p) := by
  classical
  obtain ⟨t, ht, hgrid⟩ := exists_interior_tensor_grid d k
  obtain ⟨ε, K, hε, hK, hinv⟩ := exists_tensorPolynomialGrid_perturbation (d := d) t ht
  let ρ : ℝ := min (ε / 2) (1 / 4)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρε : ρ ≤ ε := by dsimp [ρ]; have := min_le_left (ε / 2) (1 / 4); linarith
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  let q : ℝ := Real.sqrt (ρ ^ d)
  have hq : 0 < q := by dsimp [q]; exact Real.sqrt_pos.2 (by positivity)
  refine ⟨K / q, by positivity, ?_⟩
  intro p hp R hR
  have hd : ∀ i : Fin d, p.degreeOf i ≤ k := fun i => (degreeOf_le_totalDegree p i).trans hp
  let v : (Fin d → Fin (k + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun b => WithLp.toLp 2 (fun i => t (b i))
  have hnorm : ∀ b, ‖R • v b‖ ≤ R / 4 := by
    intro b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have h := hgrid b
    change ‖v b‖ ≤ 1 / 4 at h
    nlinarith
  have hsub : ∀ b, ball (R • v b) (R * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro b x hx
    rw [mem_ball] at hx ⊢
    have hb := hnorm b
    calc
      dist x 0 ≤ dist x (R • v b) + dist (R • v b) 0 := dist_triangle _ _ _
      _ < R * ρ + R / 4 := by simpa only [dist_zero_right] using add_lt_add_of_lt_of_le hx hb
      _ ≤ R := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hρ4)]
  have hratio : R * ρ / R = ρ := by field_simp
  have hN : 0 ≤ continuumBallSeminorm 0 R (continuumPolynomial p) :=
    apply_nonneg (continuumBallSeminorm 0 R) _
  apply le_of_forall_pos_le_add
  intro e he
  let η : ℝ := q * e / K
  have hη : 0 < η := by dsimp [η]; positivity
  have hsample : ∀ b : Fin d → Fin (k + 1),
      ∃ x ∈ ball (R • v b) (R * ρ),
        |(continuumPolynomial p).val x| ≤ (continuumBallSeminorm 0 R (continuumPolynomial p) + η) / q := by
    intro b
    have h := exists_small_value_on_ball (continuumPolynomial p) 0 (R • v b) hR
      (mul_pos hR hρ) (hsub b) hη
    simpa only [hratio, q] using h
  choose x hx hval using hsample
  let y : (Fin d → Fin (k + 1)) → Fin d → ℝ := fun b i => x b i / R
  have hy : ∀ b i, |y b i - t (b i)| ≤ ε := by
    intro b i
    have hdist : ‖x b - R • v b‖ < R * ρ := by
      simpa only [mem_ball, dist_eq_norm] using hx b
    have hi := PiLp.norm_apply_le (x b - R • v b) i
    have hi' : |x b i - R * t (b i)| ≤ ‖x b - R • v b‖ := by
      simpa [v, Real.norm_eq_abs] using hi
    have hcoord : |y b i - t (b i)| = |x b i - R * t (b i)| / R := by
      have heq : y b i - t (b i) = (x b i - R * t (b i)) / R := by
        dsimp [y]
        field_simp
      rw [heq, abs_div, abs_of_pos hR]
    have hh : ‖x b - R • v b‖ / R < ρ :=
      (div_lt_iff₀ hR).2 (by nlinarith [hdist])
    rw [hcoord]
    exact (div_le_div_of_nonneg_right hi' hR.le).trans ((le_of_lt hh).trans hρε)
  have hM : 0 ≤ (continuumBallSeminorm 0 R (continuumPolynomial p) + η) / q := by positivity
  have hsamp : ‖fun b => tensorPolynomialEval (continuumScaledCoefficients k p R) (y b)‖ ≤
      (continuumBallSeminorm 0 R (continuumPolynomial p) + η) / q := by
    apply (pi_norm_le_iff_of_nonneg hM).2
    intro b
    have heval : tensorPolynomialEval (continuumScaledCoefficients k p R) (y b) =
        (continuumPolynomial p).val (x b) := by
      rw [continuumPolynomial_apply]
      have hxy : (fun i => R * y b i) = fun i => x b i := by
        funext i
        dsimp [y]
        field_simp
      unfold continuumScaledCoefficients
      rw [tensorPolynomialEval_rescaled_coeff (k := k) p hd R (y b), hxy]
    simpa only [Real.norm_eq_abs, heval] using hval b
  calc
    _ ≤ K * ‖fun b => tensorPolynomialEval (continuumScaledCoefficients k p R) (y b)‖ :=
      hinv y hy _
    _ ≤ K * ((continuumBallSeminorm 0 R (continuumPolynomial p) + η) / q) :=
      mul_le_mul_of_nonneg_left hsamp hK.le
    _ = K / q * continuumBallSeminorm 0 R (continuumPolynomial p) + e := by
      dsimp [η]
      field_simp


/-- The rescaled coefficient norm grows at most by the degree power of the radius ratio. -/
theorem continuumScaledCoefficients_growth (k : ℕ) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ k) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ‖continuumScaledCoefficients k p R‖ ≤
      (R / r) ^ k * ‖continuumScaledCoefficients k p r‖ := by
  classical
  have hratio : 1 ≤ R / r := (one_le_div hr).2 hrR
  have hratio0 : 0 ≤ R / r := by linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro a
  by_cases ha : tensorIndexExponent a ∈ p.support
  · have hdeg : ∑ i, (a i : ℕ) ≤ k := by
      have h := (le_totalDegree ha).trans hp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      simpa only [tensorIndexExponent_apply] using h
    have hprod : (∏ i, R ^ (a i : ℕ)) =
        (R / r) ^ (∑ i, (a i : ℕ)) * (∏ i, r ^ (a i : ℕ)) := by
      calc
        _ = ∏ i, ((R / r) * r) ^ (a i : ℕ) := by rw [div_mul_cancel₀ R hr.ne']
        _ = _ := by simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    have he : continuumScaledCoefficients k p R a =
        (R / r) ^ (∑ i, (a i : ℕ)) * continuumScaledCoefficients k p r a := by
      simp only [continuumScaledCoefficients, hprod]
      ring
    rw [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg (pow_nonneg hratio0 _)]
    have hpow := pow_le_pow_right₀ hratio hdeg
    have hc : |continuumScaledCoefficients k p r a| ≤ ‖continuumScaledCoefficients k p r‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (continuumScaledCoefficients k p r) a
    exact mul_le_mul hpow hc (abs_nonneg _) (pow_nonneg hratio0 _)
  · have hz : coeff (tensorIndexExponent a) p = 0 := notMem_support_iff.mp ha
    simp only [continuumScaledCoefficients, hz, zero_mul, Real.norm_eq_abs, abs_zero]
    positivity

/-- Polynomial normalized `L²` norms grow at most by the degree power of the radius ratio. -/
theorem exists_continuumBallSeminorm_polynomial_growth [NeZero d] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ k →
      ∀ r R : ℝ, 0 < r → r ≤ R →
        continuumBallSeminorm 0 R (continuumPolynomial p) ≤
          C * (R / r) ^ k * continuumBallSeminorm 0 r (continuumPolynomial p) := by
  obtain ⟨K, hK, hKbound⟩ := exists_continuumScaledCoefficients_le (d := d) k
  let A : ℝ := Fintype.card (Fin d → Fin (k + 1))
  have hA : 0 < A := by dsimp [A]; exact Nat.cast_pos.2 Fintype.card_pos
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  intro p hp r R hr hrR
  have hR : 0 < R := hr.trans_le hrR
  have hratio : 0 ≤ (R / r) ^ k := by positivity
  calc
    _ ≤ A * ‖continuumScaledCoefficients k p R‖ := continuumBallSeminorm_polynomial_le k p hp hR
    _ ≤ A * ((R / r) ^ k * ‖continuumScaledCoefficients k p r‖) :=
      mul_le_mul_of_nonneg_left (continuumScaledCoefficients_growth k p hp hr hrR) hA.le
    _ ≤ A * ((R / r) ^ k * (K * continuumBallSeminorm 0 r (continuumPolynomial p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKbound p hp r hr) hratio) hA.le
    _ = _ := by ring

end Rigidity.Proofs.Regularity
