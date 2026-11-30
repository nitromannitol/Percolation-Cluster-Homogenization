import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonHarmonicPoly

/-!
# Coefficients of lattice harmonic Newton polynomials

The lattice Laplacian lowers two degrees in one coordinate, giving linear equations on the
centered Newton coefficients. A harmonic Newton polynomial splits into harmonic parts of
lower and highest degree.
-/

namespace Rigidity.Proofs.Regularity

open Finset

variable {d : ℕ}

/-- The lattice Laplacian vanishes exactly when the shifted coefficient sums vanish. -/
theorem latticeLaplacian_latticeNewtonSum_eq_zero_iff (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) :
    (∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0) ↔
      ∀ b : Fin d →₀ ℕ, b.sum (fun _ n => n) + 2 ≤ k →
        (∑ i, c (b + Finsupp.single i 2)) = 0 := by
  classical
  by_cases hk : k < 2
  · constructor
    · intro _ b hb
      omega
    · intro _ x
      exact latticeLaplacian_latticeNewtonSum_eq_zero_of_le_one k c (by omega) x
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    have heq : k = n + 2 := by omega
    rw [heq]
    constructor
    · intro h b hb
      have hz : latticeNewtonSum n (fun b => ∑ i, c (b + Finsupp.single i 2)) = 0 := by
        funext x
        simpa only [latticeLaplacian_latticeNewtonSum, Pi.zero_apply] using h x
      have hdiff : centeredLatticeDifference b (0 : (Fin d → ℤ) → ℝ) 0 = 0 := by
        have hzfun : (0 : (Fin d → ℤ) → ℝ) = fun _ => 0 := by
          funext x
          simp only [Pi.zero_apply]
        rw [hzfun]
        simpa using centeredLatticeDifference_const_mul b 0 (fun _ => 0) 0
      have hcoeff := centeredLatticeDifference_latticeNewtonSum n
        (fun b => ∑ i, c (b + Finsupp.single i 2)) b (by omega)
      rw [hz, hdiff] at hcoeff
      exact hcoeff.symm
    · intro h x
      rw [latticeLaplacian_latticeNewtonSum]
      unfold latticeNewtonSum
      apply sum_eq_zero
      intro b hb
      have hdeg := mem_latticePolynomialIndices.mp hb
      change (∑ i, c (b + Finsupp.single i 2)) * latticeBinomial b x = 0
      rw [h b (by omega), zero_mul]

/-- Retain only coefficients whose total degree is `k + 1`. -/
noncomputable def latticeNewtonTopCoefficients (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) : (Fin d →₀ ℕ) → ℝ :=
  fun a => if a.sum (fun _ n => n) = k + 1 then c a else 0

/-- A Newton sum separates into its lower-degree sum and its top-degree sum. -/
theorem latticeNewtonSum_split_top (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ) :
    latticeNewtonSum (k + 1) c =
      latticeNewtonSum k c + latticeNewtonSum (k + 1) (latticeNewtonTopCoefficients k c) := by
  classical
  let low : (Fin d →₀ ℕ) → ℝ :=
    fun a => if a ∈ latticePolynomialIndices d k then c a else 0
  have he : latticeNewtonSum (k + 1) c =
      latticeNewtonSum (k + 1) (low + latticeNewtonTopCoefficients k c) := by
    funext x
    simp only [latticeNewtonSum]
    apply sum_congr rfl
    intro a ha
    have hdeg := mem_latticePolynomialIndices.mp ha
    by_cases hlow : a.sum (fun _ n => n) ≤ k
    · have htop : a.sum (fun _ n => n) ≠ k + 1 := by omega
      simp [low, latticeNewtonTopCoefficients, mem_latticePolynomialIndices, hlow, htop]
    · have htop : a.sum (fun _ n => n) = k + 1 := by omega
      simp [low, latticeNewtonTopCoefficients, mem_latticePolynomialIndices, htop]
  rw [he, latticeNewtonSum_add, latticeNewtonSum_extend (by omega : k ≤ k + 1)]

/-- The lower-degree part of a harmonic Newton sum is harmonic. -/
theorem latticeLaplacian_latticeNewtonSum_lower_eq_zero (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ)
    (h : ∀ x, latticeLaplacian (latticeNewtonSum (k + 1) c) x = 0) :
    ∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0 := by
  apply (latticeLaplacian_latticeNewtonSum_eq_zero_iff k c).2
  intro b hb
  exact (latticeLaplacian_latticeNewtonSum_eq_zero_iff (k + 1) c).1 h b (by omega)

/-- The top-degree part of a harmonic Newton sum is harmonic. -/
theorem latticeLaplacian_latticeNewtonSum_top_eq_zero (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ)
    (h : ∀ x, latticeLaplacian (latticeNewtonSum (k + 1) c) x = 0) :
    ∀ x, latticeLaplacian (latticeNewtonSum (k + 1) (latticeNewtonTopCoefficients k c)) x = 0 := by
  have hlow := latticeLaplacian_latticeNewtonSum_lower_eq_zero k c h
  have he : latticeNewtonSum (k + 1) (latticeNewtonTopCoefficients k c) =
      fun x => latticeNewtonSum (k + 1) c x - latticeNewtonSum k c x := by
    funext x
    have hsplit := congrFun (latticeNewtonSum_split_top k c) x
    simp only [Pi.add_apply] at hsplit
    linarith
  intro x
  rw [he, latticeLaplacian_sub, h x, hlow x, sub_self]

end Rigidity.Proofs.Regularity
