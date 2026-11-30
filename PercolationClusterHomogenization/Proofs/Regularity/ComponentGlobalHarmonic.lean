import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville
import PercolationClusterHomogenization.Proofs.Regularity.ClusterOrderOne

/-!
# The linear space of globally harmonic functions on an open component
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- Globally harmonic functions form a real submodule. -/
noncomputable def componentGlobalHarmonic (C : OpenComponent ω) : Submodule ℝ (C → ℝ) where
  carrier := {u | ∀ x, componentLaplacian C u x = 0}
  zero_mem' x := by simp [componentLaplacian]
  add_mem' {u v} hu hv x := by
    change componentLaplacian C (u + v) x = 0
    have he : componentLaplacian C (u + v) x =
        componentLaplacian C u x + componentLaplacian C v x := by
      simp only [componentLaplacian, Pi.add_apply, add_sub_add_comm, sum_add_distrib]
    rw [he, hu x, hv x, add_zero]
  smul_mem' a {u} hu x := by
    change componentLaplacian C (a • u) x = 0
    have he : componentLaplacian C (a • u) x = a * componentLaplacian C u x := by
      simp only [componentLaplacian, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_sum]
    rw [he, hu x, mul_zero]

/-- Subtracting a globally harmonic function preserves harmonicity in a ball. -/
theorem IsHarmonicInBall.sub_of_componentGlobalHarmonic {C : OpenComponent ω} {R : ℝ}
    {u v : C → ℝ} (hu : IsHarmonicInBall C R u) (hv : v ∈ componentGlobalHarmonic C) :
    IsHarmonicInBall C R (u - v) := by
  intro x hx hnb
  exact (componentLaplacian_sub C u v x).trans (by rw [hu x hx hnb, hv x, sub_self])

/-- A globally harmonic function is harmonic on every origin ball. -/
theorem IsHarmonicInBall.of_componentGlobalHarmonic {C : OpenComponent ω} (R : ℝ)
    {u : C → ℝ} (hu : u ∈ componentGlobalHarmonic C) : IsHarmonicInBall C R u :=
  fun x _ _ => hu x

end Rigidity.Proofs.Regularity
