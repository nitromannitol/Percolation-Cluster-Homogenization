import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms

/-!
# A subquadratic datum estimate above a fixed-moment scale

A dimension-dependent exponent below two allows both partition moments in the
datum gradient estimate to be controlled by one fixed partition moment.
-/

open Finset MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal

namespace Rigidity.Dirichlet

variable {d : ℕ} {ω : Configuration d}

/-- The subquadratic exponent used for the lattice datum. -/
noncomputable def datumSubquadraticExponent (d : ℕ) : ℝ := 2 - 1 / (16 * (d : ℝ))

/-- A fixed partition moment sufficient for the subquadratic datum estimate. -/
def datumPartitionMomentOrder (d : ℕ) : ℕ := 64 * d ^ 2 + d

/-- The dimension-dependent tail exponent of the fixed partition-moment scale. -/
noncomputable def datumPartitionScaleExponent (d : ℕ) : ℝ :=
  min ((1 : ℝ) / ((2 * (2 * d + datumPartitionMomentOrder d + 1) : ℕ) : ℝ))
    ((d : ℝ) / (d + datumPartitionMomentOrder d))

/-- The datum exponent is at least one and strictly less than two. -/
theorem datumSubquadraticExponent_bounds (hd : 2 ≤ d) :
    1 ≤ datumSubquadraticExponent d ∧ datumSubquadraticExponent d < 2 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 16 * d := by positivity
  have hgap : (0 : ℝ) < 1 / (16 * d) := by positivity
  have hgap1 : (1 : ℝ) / (16 * d) ≤ 1 := (div_le_one hden).2 (by linarith)
  unfold datumSubquadraticExponent
  constructor <;> linarith

/-- The two partition moments needed for the datum are bounded by the fixed moment order. -/
theorem datum_partition_moment_orders_le (hd : 2 ≤ d) :
    (datumSubquadraticExponent d * d - 1) * (2 / (2 - datumSubquadraticExponent d)) ≤
        (datumPartitionMomentOrder d : ℝ) ∧
      (datumSubquadraticExponent d * d) * (2 / (2 - datumSubquadraticExponent d)) + d ≤
        (datumPartitionMomentOrder d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hgap : 2 - datumSubquadraticExponent d = 1 / (16 * (d : ℝ)) := by
    unfold datumSubquadraticExponent
    ring
  have hquot : (2 : ℝ) / (2 - datumSubquadraticExponent d) = 32 * d := by
    rw [hgap]
    field_simp
    norm_num
  have htd : datumSubquadraticExponent d * d = 2 * (d : ℝ) - 1 / 16 := by
    unfold datumSubquadraticExponent
    field_simp
  have hN : (datumPartitionMomentOrder d : ℝ) = 64 * (d : ℝ) ^ 2 + d := by
    unfold datumPartitionMomentOrder
    push_cast
    ring
  rw [hquot, htd, hN]
  constructor <;> nlinarith

/-- A fixed partition-moment bound controls the normalized subquadratic datum gradient. -/
theorem innerRpowSum_cubeDatum_subquadratic_le (hd : 2 ≤ d) (hP : PartitionEvent ω) {m : ℕ}
    (hU : PartitionResolved ω ⟨m, 0⟩) {CM : ℝ}
    (hmom : (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ (datumPartitionMomentOrder d : ℝ)) /
        ((3 : ℝ) ^ m) ^ d ≤ CM) (u : Vertex d → ℝ) :
    innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (cubeDatum (by omega) hP m hU u) (datumSubquadraticExponent d) /
        ((3 : ℝ) ^ m) ^ d ≤
      cubeDatumConst d (datumSubquadraticExponent d) 2 CM *
        cubeGradNorm ω m 2 u ^ datumSubquadraticExponent d := by
  obtain ⟨ht1, ht2⟩ := datumSubquadraticExponent_bounds hd
  obtain ⟨hord1, hord2⟩ := datum_partition_moment_orders_le hd
  have hbound (a : ℝ) (ha : a ≤ (datumPartitionMomentOrder d : ℝ)) :
      (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
        ((3 : ℝ) ^ (partitionCube ω x).scale) ^ a) / ((3 : ℝ) ^ m) ^ d ≤ CM := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)).trans hmom
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ha
  exact sum_abs_grad_cubeDatum_rpow_div_le (by omega) hP hU ht1 ht2
    (hbound _ hord1) (hbound _ hord2) u

/-- Above a dimension-only stochastic scale, the subquadratic datum gradient is controlled by
the quadratic cluster gradient norm on every resolved origin cube. -/
theorem exists_subquadratic_datum_fixed_scale [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ 0 < datumPartitionScaleExponent d ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ IsOsBond d p M (datumPartitionScaleExponent d) θ ∧
      ∀ᵐ ω ∂(latticeBondLaw d p), ∃ hP : PartitionEvent ω, ∀ m : ℕ, M ω ≤ 3 ^ m →
        ∀ (hU : PartitionResolved ω ⟨m, 0⟩) (u : Vertex d → ℝ),
          innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
              (cubeDatum (by omega) hP m hU u) (datumSubquadraticExponent d) /
              ((3 : ℝ) ^ m) ^ d ≤
            C * cubeGradNorm ω m 2 u ^ datumSubquadraticExponent d := by
  have hN : (1 : ℝ) ≤ datumPartitionMomentOrder d := by
    have h : 1 ≤ datumPartitionMomentOrder d := by unfold datumPartitionMomentOrder; omega
    exact_mod_cast h
  obtain ⟨r, CM, hr, hCM, hrdef, M, hMm, hM0, hMos, hM⟩ :=
    cubeMinimalScales_with_exponent hd hpc (datumPartitionMomentOrder d : ℝ) hN
  have hr' : r = datumPartitionScaleExponent d := by
    rw [hrdef]
    simp only [Nat.ceil_natCast, datumPartitionScaleExponent]
  rw [hr'] at hr hMos
  refine ⟨max 1 (cubeDatumConst d (datumSubquadraticExponent d) 2 CM), CM,
    lt_of_lt_of_le one_pos (le_max_left _ _), hCM, hr, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hM, (partition_estimates hd hpc).1] with ω hM' hP
  refine ⟨hP, fun m hm hU u => ?_⟩
  exact (innerRpowSum_cubeDatum_subquadratic_le hd hP hU (hM' m hm).1 u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (cubeGradNorm_nonneg _ _ _ _) _))

end Rigidity.Dirichlet
