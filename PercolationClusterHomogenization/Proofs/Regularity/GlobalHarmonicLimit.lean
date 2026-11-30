import PercolationClusterHomogenization.Proofs.Regularity.PlanarCorrectorConstruction

/-!
# Compactness for locally harmonic approximations on growing balls

Bounds on all smaller balls give coordinatewise compactness. On each fixed vertex, the finite
sum defining the Laplacian passes to the resulting subsequential limit.
-/

namespace Rigidity.Proofs.Regularity

open Filter LatticeProb LatticeProb.Percolation
open scoped BigOperators Topology

variable {d : ℕ} {ω : Configuration d}

/-- Pointwise compactness of a sequence of local approximants with bounds on every fixed ball. -/
theorem exists_globalHarmonic_of_ball_bounds (C : OpenComponent ω)
    (v : ℕ → C → ℝ) (f : C → ℝ) (R B : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ x : C, ∀ᶠ n : ℕ in atTop, componentLaplacian C (v n) x = 0)
    (hB : ∀ j n : ℕ, j ≤ n → componentBallL2 C 0 (R j) (v n - f) ≤ B j) :
    ∃ u : C → ℝ, (∀ x, componentLaplacian C u x = 0) ∧
      ∀ j : ℕ, componentBallL2 C 0 (R j) (u - f) ≤ B j := by
  have hrad (x : C) : ∃ j : ℕ, x ∈ componentEuclideanBall C 0 (R j) := by
    have h := hR.eventually_gt_atTop
      (dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)))
    obtain ⟨j, hj⟩ := h.exists
    exact ⟨j, (mem_componentEuclideanBall _ _ _ _).2 hj⟩
  choose J hJ using hrad
  let b (x : C) : ℝ := ((componentEuclideanBall C 0 (R (J x))).card : ℝ) * B (J x) +
    ∑ n ∈ Finset.range (J x), |v n x - f x|
  have hb₀ (x : C) : 0 ≤ B (J x) :=
    (componentBallL2_nonneg C 0 _ _).trans (hB _ _ le_rfl)
  have hb (n : ℕ) (x : C) : |v n x - f x| ≤ b x := by
    rcases lt_or_ge n (J x) with hn | hn
    · have h := Finset.single_le_sum (f := fun k => |v k x - f x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
      exact h.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hb₀ x)))
    · have h := Rigidity.Proofs.S2.abs_le_card_mul_componentBallL2 C 0 (R (J x)) (v n - f) (hJ x)
      exact h.trans ((mul_le_mul_of_nonneg_left (hB _ _ hn) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  let K : Set (C → ℝ) := Set.pi Set.univ fun x => Set.Icc (f x - b x) (f x + b x)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hvK (n : ℕ) : v n ∈ K := by
    intro x _
    obtain ⟨hl, hr⟩ := abs_le.1 (hb n x)
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  obtain ⟨u, -, φ, hφ, hlim⟩ := hK.isSeqCompact hvK
  have hlim' (x : C) : Tendsto (fun n => v (φ n) x) atTop (𝓝 (u x)) :=
    tendsto_pi_nhds.1 hlim x
  refine ⟨u, fun x => ?_, fun j => ?_⟩
  · have hL : Tendsto (fun n => componentLaplacian C (v (φ n)) x) atTop
        (𝓝 (componentLaplacian C u x)) := by
      unfold componentLaplacian
      exact tendsto_finsetSum _ fun y _ => (hlim' y).sub (hlim' x)
    have hL₀ : ∀ᶠ n : ℕ in atTop, componentLaplacian C (v (φ n)) x = 0 :=
      hφ.tendsto_atTop.eventually (hv x)
    exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (hL₀.mono fun _ h => h.symm))
  · have hL := tendsto_componentBallL2 C 0 (R j) (g := fun n => v (φ n) - f)
      (g₀ := u - f) (fun x => (hlim' x).sub tendsto_const_nhds)
    exact le_of_tendsto hL ((eventually_ge_atTop j).mono fun n hn => hB j (φ n)
      (hn.trans (hφ.id_le n)))


end Rigidity.Proofs.Regularity
