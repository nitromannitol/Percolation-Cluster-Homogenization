import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments
import PercolationClusterHomogenization.Proofs.Partition.LambdaOs

/-!
# The stochastic size factor in the collar bound

The square root of the average partition-size power of order `4d - 3`
has a stretched-exponential tail with exponent at least `1 / (2d - 1)`.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The size factor in the collar energy estimate has the exponent of
the localization energy bound, with a scale uniform in the cube. -/
theorem exists_osBound_sqrt_partitionSizeSum_div [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hp : criticalProbability d < (p : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : TriadicCube d,
      OsBound (latticeBondLaw d p) (1 / (2 * (d : ℝ) - 1)) C
        (fun ω => √(partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / U.latticeVolume)) := by
  let k := 4 * d - 3
  have hk : 0 < k := by dsimp only [k]; omega
  obtain ⟨L, c, hL, hc, hgood⟩ := exists_measure_not_mem_goodCubes_le hd hp
  have hprob (T : TriadicCube d) : latticeBondLaw d p {ω | T ∉ TriadicCube.goodCubes ω} ≤
      ENNReal.ofReal L * ENNReal.ofReal (Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ (1 : ℝ))) := by
    rw [Real.rpow_one, ← ENNReal.ofReal_mul hL]
    exact hgood T
  obtain ⟨C, hC, hsize⟩ := exists_osBound_avg_stoppingSize_general (latticeBondLaw d p)
    TriadicCube.goodCubes TriadicCube.measurableSet_mem_goodCubes
    (ENNReal.ofReal L) ENNReal.ofReal_ne_top one_pos le_rfl hc hprob hk
  refine ⟨√C, Real.sqrt_pos.2 hC, fun U => ?_⟩
  have hs : U.toIntegerCube.vertices.Nonempty :=
    ⟨U.center, (U.mem_toIntegerCube_vertices _).2 U.center_mem⟩
  have h := hsize U.toIntegerCube.vertices hs
  rw [U.card_toIntegerCube_vertices] at h
  change OsBound (latticeBondLaw d p) (1 / (k : ℝ)) C
    (fun ω => partitionSizeSum ω U.toIntegerCube.vertices k / U.latticeVolume) at h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (k : ℝ) = 4 * (d : ℝ) - 3 := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * d), Nat.cast_mul]
    norm_num
  have hexp : 1 / (2 * (d : ℝ) - 1) ≤ 2 / (k : ℝ) := by
    apply (div_le_div_iff₀ (by linarith) (by positivity)).2
    rw [hk']
    linarith
  intro t ht
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
  refine (measure_mono ?_).trans ((h (t ^ 2) ht₂).trans ?_)
  · intro ω hω
    simp only [Set.mem_setOf_eq, max_eq_left (Real.sqrt_nonneg _)] at hω
    have htC : 0 ≤ t * √C := mul_nonneg ht₀ (Real.sqrt_nonneg _)
    have hsq := (Real.lt_sqrt htC).1 hω
    rw [mul_pow, Real.sq_sqrt hC.le] at hsq
    exact hsq.trans_le (le_max_left _ _)
  · have hpow : (t ^ 2) ^ (1 / (k : ℝ)) = t ^ (2 / (k : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht₀, mul_one_div]
    rw [hpow]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
      (Real.rpow_le_rpow_of_exponent_le ht hexp)))

end Rigidity.Percolation
