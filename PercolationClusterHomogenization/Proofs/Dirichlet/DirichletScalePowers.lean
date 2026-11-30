import PercolationClusterHomogenization.Proofs.Density.ScaleInputsFaithful

/-!
# Powers of minimal scales and mesoscopic errors
-/

namespace Rigidity.Proofs.S2

open LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {p : unitInterval}

/-- Taking an integer power of a nonnegative scale divides its stretched-exponential exponent
by that integer. -/
theorem IsOsBond.pow {X : Configuration d → ℝ} {s θ : ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hθ : 0 < θ) {J : ℕ} (hJ : 0 < J)
    (h : IsOsBond d p X s θ) :
    IsOsBond d p (fun ω => X ω ^ J) (s / (J : ℝ)) (θ ^ J) := by
  have he (ω : Configuration d) :
      Real.rpow (Max.max (X ω ^ J / θ ^ J) 0) (s / (J : ℝ)) =
        Real.rpow (Max.max (X ω / θ) 0) s := by
    change (Max.max (X ω ^ J / θ ^ J) 0) ^ (s / (J : ℝ)) =
      (Max.max (X ω / θ) 0) ^ s
    have hY : 0 ≤ X ω / θ := div_nonneg (hX ω) hθ.le
    rw [← div_pow, max_eq_left (pow_nonneg hY _), max_eq_left hY,
      ← Real.rpow_natCast (X ω / θ) J, ← Real.rpow_mul hY]
    congr 1
    have hJ' : (J : ℝ) ≠ 0 := (Nat.cast_pos.2 hJ).ne'
    field_simp
  simpa only [IsOsBond, he] using h

end Rigidity.Proofs.S2

namespace Rigidity.Dirichlet

/-- The loss from a cutoff at scale n consumes at most half the homogenization rate
on a cube of scale J n when the ratio of scales is chosen sufficiently large. -/
theorem mesoscopic_loss_mul_decay_le (n J : ℕ) {α e : ℝ}
    (h : e ≤ (J : ℝ) * (α / 2)) :
    ((3 : ℝ) ^ n) ^ e * ((3 : ℝ) ^ (J * n)) ^ (-α) ≤
      ((3 : ℝ) ^ (J * n)) ^ (-(α / 2)) := by
  have he : (3 : ℝ) ^ (J * n) = ((3 : ℝ) ^ n) ^ J := by rw [← pow_mul, Nat.mul_comm]
  let S : ℝ := (3 : ℝ) ^ n
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  rw [he]
  change S ^ e * (S ^ J) ^ (-α) ≤ (S ^ J) ^ (-(α / 2))
  rw [← Real.rpow_natCast S J, ← Real.rpow_mul (one_pos.le.trans hS),
    ← Real.rpow_mul (one_pos.le.trans hS), ← Real.rpow_add (one_pos.trans_le hS)]
  exact Real.rpow_le_rpow_of_exponent_le hS (by linarith only [h])

end Rigidity.Dirichlet
