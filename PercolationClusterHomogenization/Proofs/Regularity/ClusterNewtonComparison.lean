import PercolationClusterHomogenization.Proofs.Regularity.ScaledNewtonExpansion
import PercolationClusterHomogenization.Proofs.Regularity.ClusterPolynomialSampling
import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicTwoTop

/-!
# Norm comparison and slopes of Newton polynomials on a cluster

A perturbed tensor grid controls the rescaled coefficients on the cluster. The uniform
change of basis then compares the paired lattice and continuum polynomials.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- The clustered lattice and continuum polynomials paired by their Newton coefficients
have an error of order `R⁻¹`, and the lattice polynomial has the corresponding slope bound. -/
theorem exists_clusterNewtonPolynomialComparison (d k : ℕ) {κ κ₀ : ℝ}
    (hκ : 0 < κ) (hκ₀ : 0 < κ₀) :
    ∃ B L : ℝ, 1 ≤ B ∧ 0 < L ∧ ∀ {ω : Configuration d}
      (C : OpenComponent ω) {M R : ℝ}, B * max M 1 ≤ R →
      κ₀ * R ^ d ≤ (componentEuclideanBall C 0 R).card →
      (∀ (m : ℕ) (j : Vertex d), M ≤ (3 : ℝ) ^ m →
        (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
          (latticeEuclideanEmbedding 0) < ((3 : ℝ) ^ m) ^ 2) →
        κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C 0 (((3 : ℝ) ^ m) ^ 2) m j).card) →
      ∀ c : (Fin d →₀ ℕ) → ℝ,
      let W := latticeNewtonSum k c
      let w : C → ℝ := fun x => W x.val
      let f : C → ℝ := fun x => eval (fun i => (x.val i : ℝ))
        (polynomialOfLatticeNewtonCoefficients k c)
      clusterBallVolumeL2 C R (w - f) ≤ L / R * clusterBallVolumeL2 C R w ∧
      clusterBallVolumeL2 C R (f - w) ≤ L / R * clusterBallVolumeL2 C R f ∧
      ∀ y z : Vertex d, (∀ i, |(y i : ℝ)| ≤ R) → (∀ i, |(z i : ℝ)| ≤ R) →
        |W y - W z| ≤ (L / R * clusterBallVolumeL2 C R w) * ∑ i, |(y i : ℝ) - (z i : ℝ)| := by
  obtain ⟨B₀, K₀, hB₀, hK₀, hsample⟩ := exists_tensorPolynomialEval_le_componentBallL2 d k
  obtain ⟨J, hJ, hLip⟩ := exists_scaledNewtonExpansion_lipschitz d k
  let P := (K₀ / Real.sqrt κ) * Real.sqrt (1 / κ₀)
  have hP : 0 < P := by dsimp [P]; positivity
  let Q : ℝ := 5 ^ d * J
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let B := max B₀ (max (2 * Q * P) 1)
  let L := 2 * P * (Q + J)
  refine ⟨B, L, hB₀.trans (le_max_left _ _), by dsimp [L]; positivity, ?_⟩
  intro ω C M R hR hcard hcube c
  let p := polynomialOfLatticeNewtonCoefficients k c
  let W := latticeNewtonSum k c
  let w : C → ℝ := fun x => W x.val
  let f : C → ℝ := fun x => eval (fun i => (x.val i : ℝ)) p
  let a (j : Fin d → Fin (k + 1)) := coeff (tensorIndexExponent j) p * ∏ i, R ^ (j i : ℕ)
  let τ := 1 / R
  let N := clusterBallVolumeL2 C R
  have hBW : B ≤ R := (le_mul_of_one_le_right (by dsimp [B]; positivity) (le_max_right M 1)).trans hR
  have hR₁ : 1 ≤ R := (hB₀.trans (le_max_left _ _)).trans hBW
  have hR₀ := zero_lt_one.trans_le hR₁
  have hτ₀ : 0 < τ := one_div_pos.mpr hR₀
  have hτ : |τ| ≤ 1 := by rw [abs_of_pos hτ₀]; exact (div_le_one hR₀).2 hR₁
  have hp (i : Fin d) : p.degreeOf i ≤ k := (degreeOf_le_totalDegree p i).trans
    (totalDegree_polynomialOfLatticeNewtonCoefficients_le k c)
  have hs : ‖a‖ ≤ P * N f := by
    have he : (fun x : C => tensorPolynomialEval a (fun i => (x.val i : ℝ) / R)) = f := by
      funext x
      rw [tensorPolynomialEval_rescaled_coeff p hp R]
      have hx : (fun i => R * ((x.val i : ℝ) / R)) = fun i => (x.val i : ℝ) := by
        funext i
        field_simp
      rw [hx]
    have hi := hsample C hκ ((mul_le_mul_of_nonneg_right (le_max_left B₀ (max (2 * Q * P) 1))
      (by positivity : 0 ≤ max M 1)).trans hR) hcube a
    rw [he] at hi
    exact hi.trans (by
      dsimp only [P, N]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (componentBallL2_le_of_card_pow C hR₀ hκ₀ hcard f)
        (by positivity))
  let scaled (x : Vertex d) (i : Fin d) := (x i : ℝ) / R
  have hscaled (x : Vertex d) (hx : ∀ i, |(x i : ℝ)| ≤ R) (i : Fin d) : |scaled x i| ≤ 1 := by
    dsimp [scaled]
    rw [abs_div, abs_of_pos hR₀]
    exact (div_le_one hR₀).2 (hx i)
  have hw (x : Vertex d) : scaledNewtonExpansion k c R (scaled x) τ = W x :=
    scaledNewtonExpansion_inv k c R hR₀ x
  have hf (x : C) : scaledNewtonExpansion k c R (scaled x.val) 0 = f x := by
    rw [scaledNewtonExpansion_zero]
    have he : (fun i : Fin d => R * ((x.val i : ℝ) / R)) = fun i => (x.val i : ℝ) := by
      funext i
      field_simp
    change eval (fun i => R * ((x.val i : ℝ) / R)) p = eval (fun i => (x.val i : ℝ)) p
    rw [he]
  have hpt (x : C) (hx : x ∈ componentEuclideanBall C 0 R) :
      |(w - f) x| ≤ J / R * ‖a‖ := by
    have hx' (i : Fin d) : |(x.val i : ℝ)| ≤ R := by
      have hb := (mem_componentEuclideanBall C 0 R x).mp hx
      have hi := PiLp.norm_apply_le (latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding 0) i
      rw [← dist_eq_norm] at hi
      exact (show |(x.val i : ℝ)| ≤ dist (latticeEuclideanEmbedding x.val)
        (latticeEuclideanEmbedding 0) by simpa [latticeEuclideanEmbedding] using hi).trans hb.le
    have h₁ := hLip c R (scaled x.val) (scaled x.val) τ 0
      (hscaled _ hx') (hscaled _ hx') hτ (by simp)
    rw [hw, hf, sub_self, norm_zero, zero_add, sub_zero, abs_of_pos hτ₀] at h₁
    change |(w - f) x| ≤ J * ‖a‖ * τ at h₁
    calc
      _ ≤ J * ‖a‖ * τ := h₁
      _ = _ := by dsimp [τ]; ring
  have hError : N (w - f) ≤ Q / R * ‖a‖ := by
    calc
      _ ≤ 5 ^ d * componentBallL2 C 0 R (w - f) := clusterBallVolumeL2_le_five_pow C hR₁ _
      _ ≤ 5 ^ d * (J / R * ‖a‖) := mul_le_mul_of_nonneg_left
        (componentBallL2_le_of_abs_le C 0 R (by positivity) hpt) (by positivity)
      _ = _ := by dsimp [Q]; ring
  have htriangle : N f ≤ N w + N (w - f) := by
    calc
      N f = N (w - (w - f)) := congrArg N (by abel)
      _ ≤ _ := clusterBallVolumeL2_sub_leD C hR₀.le _ _
  have hsmall : P * (Q / R) ≤ 1 / 2 := by
    have hsize := ((le_max_left (2 * Q * P) 1).trans (le_max_right B₀ _)).trans hBW
    rw [mul_div_assoc', div_le_iff₀ hR₀]
    linarith only [hsize]
  have hcoef : ‖a‖ ≤ 2 * P * N w := by
    have hv := hs.trans (mul_le_mul_of_nonneg_left (htriangle.trans (add_le_add le_rfl hError)) hP.le)
    have hz := mul_le_mul_of_nonneg_right hsmall (norm_nonneg a)
    linarith only [hv, hz]
  have hLQ : 2 * P * Q ≤ L := by dsimp [L]; nlinarith only [mul_nonneg hP.le hJ.le]
  have hLJ : 2 * P * J ≤ L := by dsimp [L]; nlinarith only [mul_nonneg hP.le hQ.le]
  refine ⟨?_, ?_, ?_⟩
  · change N (w - f) ≤ L / R * N w
    have h₂ := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ Q / R)
    have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLQ hR₀.le)
      (show 0 ≤ N w from Real.sqrt_nonneg _)
    calc
      _ ≤ Q / R * ‖a‖ := hError
      _ ≤ _ := h₂
      _ = _ := by ring
      _ ≤ _ := h₃
  · have hneg : N (f - w) = N (w - f) := by
      rw [show f - w = -(w - f) by abel]
      simp only [N, clusterBallVolumeL2, Pi.neg_apply, neg_sq]
    change N (f - w) ≤ L / R * N f
    rw [hneg]
    have h₂ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Q / R)
    have hLQ' : P * Q ≤ L := (show P * Q ≤ 2 * P * Q by
      nlinarith only [mul_nonneg hP.le hQ.le]).trans hLQ
    have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLQ' hR₀.le)
      (show 0 ≤ N f from Real.sqrt_nonneg _)
    calc
      _ ≤ Q / R * ‖a‖ := hError
      _ ≤ _ := h₂
      _ = _ := by ring
      _ ≤ _ := h₃
  · intro y z hy hz
    have hdist : ‖scaled y - scaled z‖ ≤ (∑ i, |(y i : ℝ) - (z i : ℝ)|) / R := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have he : scaled y i - scaled z i = ((y i : ℝ) - (z i : ℝ)) / R := by
        simp only [scaled, sub_div]
      rw [he, abs_div, abs_of_pos hR₀]
      exact div_le_div_of_nonneg_right
        (single_le_sum (f := fun j : Fin d => |(y j : ℝ) - (z j : ℝ)|)
          (fun _ _ => abs_nonneg _) (mem_univ i)) hR₀.le
    have hstep := hLip c R (scaled y) (scaled z) τ τ (hscaled _ hy) (hscaled _ hz) hτ hτ
    rw [hw, hw, sub_self, abs_zero, add_zero] at hstep
    have h₁ := mul_le_mul_of_nonneg_left hdist (show 0 ≤ J * ‖a‖ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ J * ((∑ i, |(y i : ℝ) - (z i : ℝ)|) / R) by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLJ hR₀.le)
      (show 0 ≤ N w * ∑ i, |(y i : ℝ) - (z i : ℝ)| by
        exact mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))
    change |W y - W z| ≤ (L / R * N w) * ∑ i, |(y i : ℝ) - (z i : ℝ)|
    change |W y - W z| ≤ J * ‖a‖ * ‖scaled y - scaled z‖ at hstep
    calc
      _ ≤ _ := hstep
      _ ≤ _ := h₁
      _ = _ := by ring
      _ ≤ _ := h₂
      _ = _ := by ring
      _ ≤ _ := h₃
      _ = _ := by ring

end Rigidity.Proofs.Regularity
