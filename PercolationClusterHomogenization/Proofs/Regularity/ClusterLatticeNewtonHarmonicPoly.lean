import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZero
import PercolationClusterHomogenization.Proofs.Regularity.PlanarMesoscopicTwoSteps
import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonHarmonicPoly

/-!
# Restriction of lattice harmonic Newton polynomials to a cluster

The cluster excess over these restrictions is controlled by the lattice excess and
by the cluster norm of the coarsening error.
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- Lattice harmonic Newton polynomials of degree at most `k`, restricted to `C`. -/
noncomputable def clusterLatticeNewtonHarmonicPoly [NeZero d] (C : OpenComponent ω) (k : ℕ) :
    AddSubgroup (C → ℝ) :=
  (latticeNewtonHarmonicPoly d k).map
    { toFun := fun w x => w ⟨x.val, mem_latticeComponent_supp x.val⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem mem_clusterLatticeNewtonHarmonicPoly_iff [NeZero d] (C : OpenComponent ω)
    (k : ℕ) (w : C → ℝ) :
    w ∈ clusterLatticeNewtonHarmonicPoly C k ↔
      ∃ c : (Fin d →₀ ℕ) → ℝ, (∀ x, w x = latticeNewtonSum k c x.val) ∧
        ∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0 := by
  constructor
  · rintro ⟨v, ⟨c, hvc, hc⟩, rfl⟩
    exact ⟨c, fun x => hvc ⟨x.val, mem_latticeComponent_supp x.val⟩, hc⟩
  · rintro ⟨c, hvc, hc⟩
    exact ⟨fun x => latticeNewtonSum k c x.val, ⟨c, fun _ => rfl, hc⟩, funext fun x => (hvc x).symm⟩

/-- Restriction of a near-best lattice polynomial controls the cluster excess. -/
theorem clusterExcess_latticeNewton_le [NeZero d] (C : OpenComponent ω) (k : ℕ)
    (u : C → ℝ) (U : Vertex d → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    (⨅ w : clusterLatticeNewtonHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)) ≤
      clusterBallVolumeL2 C r (u - fun x => U x.val) +
        5 ^ d * ballExcess (componentBallSeminorm (latticeComponent d) 0)
          (latticeNewtonHarmonicPoly d k) r (fun x => U x.val) := by
  apply le_add_mul_iInf (by positivity)
  rintro ⟨v, ⟨c, hvc, hc⟩⟩
  let W := latticeNewtonSum k c
  let w : C → ℝ := fun x => W x.val
  have hw : w ∈ clusterLatticeNewtonHarmonicPoly C k :=
    (mem_clusterLatticeNewtonHarmonicPoly_iff C k w).mpr ⟨c, fun _ => rfl, hc⟩
  have h₁ := iInf_le_of_le (f := fun w : clusterLatticeNewtonHarmonicPoly C k =>
    clusterBallVolumeL2 C r (u - w)) (fun _ => Real.sqrt_nonneg _) ⟨w, hw⟩
  have h₂ := clusterBallVolumeL2_triangle C (show 0 ≤ r by linarith)
    (u - fun x => U x.val) (fun x => U x.val - W x.val)
  have h₃ := clusterBallVolumeL2_le_five_pow_lattice C hr (U - W)
  have he : u - w = (u - fun x => U x.val) + fun x => U x.val - W x.val := by
    funext x
    dsimp [w]
    ring
  have he' : (fun x : latticeComponent d => (U - W) x.val) = (fun x => U x.val) - v := by
    funext x
    simp only [Pi.sub_apply, hvc x, W]
  rw [he] at h₁
  rw [he', ← componentBallSeminorm_apply] at h₃
  exact h₁.trans (h₂.trans (add_le_add le_rfl h₃))

end Rigidity.Proofs.Regularity
