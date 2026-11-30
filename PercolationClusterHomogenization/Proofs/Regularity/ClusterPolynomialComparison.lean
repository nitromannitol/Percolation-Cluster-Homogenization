import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicTwoMain

/-!
# Comparison of cluster excesses under a polynomial change of basis

Subtracting an arbitrary constant before the change of basis makes the error
proportional to the order-zero excess.
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- A comparison of polynomial spaces preserving constants transfers an excess estimate
with error bounded by the order-zero excess. -/
theorem clusterExcess_le_of_polynomial_comparison (C : OpenComponent ω)
    (P Q : AddSubgroup (C → ℝ)) (hP : clusterConstants C ≤ P) (hQ : clusterConstants C ≤ Q)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (u : C → ℝ)
    (hcompare : ∀ w ∈ Q, ∃ v ∈ P,
      clusterBallVolumeL2 C r (w - v) ≤ ε * clusterBallVolumeL2 C r w) :
    (⨅ v : P, clusterBallVolumeL2 C r (u - v)) ≤
      (1 + ε) * (⨅ w : Q, clusterBallVolumeL2 C r (u - w)) +
        ε * ⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a) := by
  rw [add_comm]
  apply le_add_mul_iInf (by positivity : 0 ≤ 1 + ε)
  intro w
  rw [add_comm]
  apply le_add_mul_iInf hε
  intro a
  let c : C → ℝ := fun _ => a
  have hc : c ∈ clusterConstants C := ⟨a, fun _ => rfl⟩
  obtain ⟨v, hv, herror⟩ := hcompare (w - c) (Q.sub_mem w.property (hQ hc))
  have hbest := iInf_le_of_le (f := fun v : P => clusterBallVolumeL2 C r (u - v))
    (fun _ => Real.sqrt_nonneg _) ⟨v + c, P.add_mem hv (hP hc)⟩
  have hnorm : clusterBallVolumeL2 C r ((w : C → ℝ) - c) ≤
      clusterBallVolumeL2 C r (u - c) + clusterBallVolumeL2 C r (u - w) := by
    rw [show (w : C → ℝ) - c = (u - c) - (u - w) by abel]
    exact clusterBallVolumeL2_sub_leD C hr _ _
  have he : u - (v + c) = (u - w) + (w - c - v) := by abel
  have htri : clusterBallVolumeL2 C r (u - (v + c)) ≤
      clusterBallVolumeL2 C r (u - w) + clusterBallVolumeL2 C r (w - c - v) := by
    rw [he]
    exact clusterBallVolumeL2_triangle C hr _ _
  exact hbest.trans (htri.trans (by
    have := herror.trans (mul_le_mul_of_nonneg_left hnorm hε)
    change _ ≤ (1 + ε) * clusterBallVolumeL2 C r (u - w) + ε * clusterBallVolumeL2 C r (u - c)
    linarith))

end Rigidity.Proofs.Regularity
