import PercolationClusterHomogenization.Proofs.Regularity.FixedReachSobolev

/-!
# Interpolation of a centered function on the crossing cluster
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

private theorem exists_sub_const_sum_eq_zero_sum_sq_le {V : Type*} (S : Finset V)
    (f : V → ℝ) :
    ∃ a : ℝ, (∑ z ∈ S, (f z - a)) = 0 ∧ (∑ z ∈ S, (f z - a) ^ 2) ≤ ∑ z ∈ S, f z ^ 2 := by
  rcases S.eq_empty_or_nonempty with he | hn
  · subst S
    exact ⟨0, by simp, by simp⟩
  let a := (∑ z ∈ S, f z) / S.card
  have hC : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have ha : (S.card : ℝ) * a = ∑ z ∈ S, f z := by
    dsimp [a]
    field_simp
  refine ⟨a, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ha, sub_self]
  · have eq (z : V) : (f z - a) ^ 2 = f z ^ 2 - 2 * a * f z + a ^ 2 := by ring
    simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← ha]
    nlinarith only [mul_nonneg hC.le (sq_nonneg a)]

/-- Center the function before Sobolev interpolation, preserving its gradient and improving
its squared norm. The target moment has an exponent strictly greater than two. -/
theorem exists_partition_centered_midpoint_le_fixed_reach (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (U : TriadicCube d)
      (hU : PartitionResolved ω U) (f : Vertex d → ℝ) {R : ℝ}, 0 ≤ R →
      (∑ z ∈ crossingClusterVertices ω U,
        ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hU).reachScale z) ^ rhReachExp d) ≤ R →
      ∃ a : ℝ, let C := crossingClusterVertices ω U
        let s := fixedSobolevExponent d
        (∑ z ∈ C, (f z - a) ^ 2) ≤ ∑ z ∈ C, f z ^ 2 ∧
        (∑ z ∈ C, |f z - a| ^ ((2 + s) / 2)) ≤
          (∑ z ∈ C, f z ^ 2) ^ (1 / 2 : ℝ) *
            (K * R ^ (1 + s / (d : ℝ) - s / 2) *
              (∑ z ∈ C, gradNormIn (openGraph ω) C f z ^ 2) ^ (s / 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hSob⟩ := exists_partition_sum_rpow_le_of_sum_eq_zero_fixed_reach hd
  refine ⟨K, hK, fun ω hP U hU f R hR hm => ?_⟩
  let C := crossingClusterVertices ω U
  let s := fixedSobolevExponent d
  obtain ⟨a, ha, haf⟩ := exists_sub_const_sum_eq_zero_sum_sq_le C f
  refine ⟨a, haf, ?_⟩
  have hs : 0 ≤ s := by dsimp [s, fixedSobolevExponent]; positivity
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum0 (g : Vertex d → ℝ) : 0 ≤ ∑ z ∈ C, g z ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhi := hSob ω hP U hU (fun z => f z - a) hR hm ha
  dsimp only at hhi
  simp only [gradNormIn_sub_const] at hhi
  have hlo := Real.rpow_le_rpow (hsum0 fun z => f z - a) haf hhalf
  have hhigh := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hhi hhalf
  refine (sum_abs_rpow_midpoint_le C (fun z => f z - a) hs).trans ?_
  exact mul_le_mul hlo hhigh (by positivity) (by positivity)

end Rigidity.Proofs.Regularity
