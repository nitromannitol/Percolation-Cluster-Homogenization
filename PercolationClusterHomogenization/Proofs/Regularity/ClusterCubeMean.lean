import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicApproximationCubes

/-!
# The reference constant attaining crossing-cluster oscillation
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- On a finite set the mean minimizes the sum of squared differences
from a constant, including the empty-set case. -/
theorem exists_sum_sq_sub_const_min {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∃ a : ℝ, ∀ b : ℝ, (∑ z ∈ S, (f z - a) ^ 2) ≤ ∑ z ∈ S, (f z - b) ^ 2 := by
  rcases S.eq_empty_or_nonempty with he | hn
  · subst S
    exact ⟨0, by simp⟩
  let a := (∑ z ∈ S, f z) / S.card
  have hC : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have ha : (S.card : ℝ) * a = ∑ z ∈ S, f z := by
    dsimp only [a]
    rw [mul_div_cancel₀ _ hC.ne']
  refine ⟨a, fun b => ?_⟩
  have hmean : (∑ z ∈ S, (f z - a)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ha, sub_self]
  have he : ∑ z ∈ S, (f z - b) ^ 2 =
      (∑ z ∈ S, (f z - a) ^ 2) + (S.card : ℝ) * (a - b) ^ 2 := by
    calc
      _ = ∑ z ∈ S, ((f z - a) ^ 2 + 2 * (a - b) * (f z - a) + (a - b) ^ 2) :=
        Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          hmean, mul_zero, add_zero]
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

/-- The oscillation on the crossing cluster is attained at a reference constant. -/
theorem exists_clusterCubeL2_eq_clusterCubeOsc (C : OpenComponent ω) (u : C → ℝ) (m : ℕ) :
    ∃ a : ℝ, clusterCubeL2 ω m (fun x => Rigidity.Section3.extend C u x - a) = clusterCubeOsc C u m := by
  let S := crossingClusterVertices ω ⟨m, 0⟩
  obtain ⟨a, ha⟩ := exists_sum_sq_sub_const_min S (Rigidity.Section3.extend C u)
  refine ⟨a, le_antisymm ?_ (clusterCubeOsc_le_clusterCubeL2 C u m a)⟩
  apply le_ciInf
  intro b
  unfold clusterCubeL2
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ha b) (by positivity))

end Rigidity.Proofs.Regularity
