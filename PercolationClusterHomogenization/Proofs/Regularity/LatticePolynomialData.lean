import PercolationClusterHomogenization.Proofs.Regularity.ScaledNewtonExpansion
import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDist

/-!
# Bounded Lipschitz lattice data from a continuum polynomial
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation MvPolynomial Rigidity.Dirichlet

variable {d : ℕ}

/-- A continuum harmonic polynomial gives a unit-conductance lattice harmonic function by
using the same factorial coefficients in the centered Newton basis. -/
theorem condLaplacian_latticeNewtonSum_eq_zero (k : ℕ) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ k) (hh : polynomialLaplacian p = 0) (x : Vertex d) :
    condLaplacian (constCond fun _ => (1 : ℝ))
      (latticeNewtonSum k (polynomialFactorialCoefficients p)) x = 0 := by
  have h := (polynomialLaplacian_polynomialOfLatticeNewtonCoefficients_eq_zero_iff
    k (polynomialFactorialCoefficients p)).1 (by
      rwa [polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients k p hp])
  exact neg_eq_zero.1 (latticeLaplacian_eq_neg_condLaplacian_cube _ x ▸ h x)

/-- On the box of radius R, the corresponding lattice polynomial has size controlled by the
rescaled continuum coefficients, with gradient and continuum comparison bounds of order 1/R. -/
theorem exists_latticeNewtonSum_polynomial_data (d k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ k →
      ∀ R : ℝ, 1 ≤ R →
        let a := fun i : Fin d → Fin (k + 1) =>
          coeff (tensorIndexExponent i) p * ∏ j, R ^ (i j : ℕ)
        let W := latticeNewtonSum k (polynomialFactorialCoefficients p)
        (∀ x : Vertex d, (∀ i, |(x i : ℝ)| ≤ R) → |W x| ≤ (1 + 2 * B) * ‖a‖) ∧
        (∀ x : Vertex d, (∀ i, |(x i : ℝ)| ≤ R) →
          |W x - eval (fun i => (x i : ℝ)) p| ≤ B / R * ‖a‖) ∧
        ∀ x y : Vertex d, (∀ i, |(x i : ℝ)| ≤ R) → (∀ i, |(y i : ℝ)| ≤ R) →
          |W x - W y| ≤ B / R * ‖a‖ * ∑ i, |(x i : ℝ) - (y i : ℝ)| := by
  obtain ⟨B, hB, hLip⟩ := exists_scaledNewtonExpansion_lipschitz d k
  refine ⟨B, hB, fun p hp R hR => ?_⟩
  dsimp only
  let a := fun i : Fin d → Fin (k + 1) => coeff (tensorIndexExponent i) p * ∏ j, R ^ (i j : ℕ)
  let c := polynomialFactorialCoefficients p
  let W := latticeNewtonSum k c
  let τ := 1 / R
  let scaled (x : Vertex d) (i : Fin d) := (x i : ℝ) / R
  have hR0 := zero_lt_one.trans_le hR
  have hτ0 : 0 < τ := one_div_pos.2 hR0
  have hτ : |τ| ≤ 1 := by rw [abs_of_pos hτ0]; exact (div_le_one hR0).2 hR
  have hscaled (x : Vertex d) (hx : ∀ i, |(x i : ℝ)| ≤ R) (i : Fin d) : |scaled x i| ≤ 1 := by
    dsimp [scaled]
    rw [abs_div, abs_of_pos hR0]
    exact (div_le_one hR0).2 (hx i)
  have hw (x : Vertex d) : scaledNewtonExpansion k c R (scaled x) τ = W x :=
    scaledNewtonExpansion_inv k c R hR0 x
  have hf (x : Vertex d) : scaledNewtonExpansion k c R (scaled x) 0 = eval (fun i => (x i : ℝ)) p := by
    rw [scaledNewtonExpansion_zero, polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients k p hp]
    have he : (fun i => R * scaled x i) = fun i => (x i : ℝ) := by
      funext i
      dsimp [scaled]
      field_simp
    rw [he]
  have hOrigin : |eval (0 : Fin d → ℝ) p| ≤ ‖a‖ := by
    let i₀ : Fin d → Fin (k + 1) := 0
    have hzero : tensorIndexExponent i₀ = 0 := by
      ext i
      simp [tensorIndexExponent_apply, i₀]
    have h₀ : a i₀ = coeff 0 p := by
      dsimp only [a]
      rw [hzero]
      simp [i₀]
    rw [eval_zero, constantCoeff_eq]
    simpa only [h₀, Real.norm_eq_abs] using norm_le_pi_norm a i₀
  have hCon (x : Vertex d) (hx : ∀ i, |(x i : ℝ)| ≤ R) :
      |W x - eval (fun i => (x i : ℝ)) p| ≤ B / R * ‖a‖ := by
    have h := hLip c R (scaled x) (scaled x) τ 0 (hscaled _ hx) (hscaled _ hx) hτ (by simp)
    rw [hw, hf, polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients k p hp,
      sub_self, norm_zero, zero_add, sub_zero, abs_of_pos hτ0] at h
    refine h.trans_eq ?_
    dsimp [a, τ]
    ring
  refine ⟨?_, hCon, ?_⟩
  · intro x hx
    have h := hLip c R (scaled x) (scaled (0 : Vertex d)) τ 0 (hscaled _ hx)
      (hscaled _ (fun i => by simpa using hR0.le)) hτ (by simp)
    rw [hw, hf, polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients k p hp] at h
    have hZero : scaled (0 : Vertex d) = 0 := by
      funext i
      simp [scaled]
    have he : (fun i : Fin d => ((0 : Vertex d) i : ℝ)) = (0 : Fin d → ℝ) := by
      funext i
      simp only [Pi.zero_apply, Int.cast_zero]
    rw [hZero, sub_zero, he] at h
    have hn : ‖scaled x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (Real.norm_eq_abs _).symm ▸ hscaled x hx i
    have hdiff : |W x - eval (0 : Fin d → ℝ) p| ≤ B * ‖a‖ * 2 := by
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sub_zero]
      linarith only [hn, hτ]
    have habs := abs_sub_le (W x) (eval (0 : Fin d → ℝ) p) 0
    simp only [sub_zero] at habs
    exact habs.trans ((add_le_add hdiff hOrigin).trans_eq (by ring))
  · intro x y hx hy
    have hdist : ‖scaled x - scaled y‖ ≤ (∑ i, |(x i : ℝ) - (y i : ℝ)|) / R := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply, show scaled x i - scaled y i = ((x i : ℝ) - (y i : ℝ)) / R by
        simp only [scaled, sub_div], abs_div, abs_of_pos hR0]
      exact div_le_div_of_nonneg_right
        (single_le_sum (f := fun j : Fin d => |(x j : ℝ) - (y j : ℝ)|)
          (fun _ _ => abs_nonneg _) (mem_univ i)) hR0.le
    have h := hLip c R (scaled x) (scaled y) τ τ (hscaled _ hx) (hscaled _ hy) hτ hτ
    rw [hw, hw, polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients k p hp,
      sub_self, abs_zero, add_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ B * ‖a‖)).trans_eq ?_)
    ring

end Rigidity.Proofs.Regularity
