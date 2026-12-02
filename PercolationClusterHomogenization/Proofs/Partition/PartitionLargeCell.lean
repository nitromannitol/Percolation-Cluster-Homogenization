import PercolationClusterHomogenization.Proofs.Partition.PartitionSize
import PercolationClusterHomogenization.Percolation.IntegerCubeCoalescenceScales

/-!
# Large cells of the global partition

The uniform stopping-size tail gives a finite-union bound for the event that
one of the partition cells meeting a triadic cube has a prescribed large scale.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- A global partition cell of scale at least `n` meeting a cube is controlled
by the stopping-size tail at the strictly smaller scale `n - 1`. -/
theorem exists_measure_large_partitionCube_le [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (A : TriadicCube d) (n : ℕ), 1 ≤ n →
      θ ≤ (3 : ℝ) ^ (n - 1) →
      latticeBondLaw d p {ω | PartitionEvent ω ∧ ∃ x ∈ A.vertices,
        n ≤ (partitionCube ω x).scale} ≤
        (A.toIntegerCube.vertices.card : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-((3 : ℝ) ^ (n - 1) / θ))) := by
  classical
  obtain ⟨θ, hθ, htail⟩ := exists_osBound_stoppingSize hd hpc
  refine ⟨θ, hθ, fun A n hn hthreshold => ?_⟩
  let t : ℝ := (3 : ℝ) ^ (n - 1) / θ
  have ht : 1 ≤ t := by
    dsimp only [t]
    apply (le_div_iff₀ hθ).2
    simpa only [one_mul] using hthreshold
  have htθ : t * θ = (3 : ℝ) ^ (n - 1) := by
    dsimp only [t]
    exact div_mul_cancel₀ _ hθ.ne'
  let E (x : Vertex d) : Set (Configuration d) :=
    {ω | t * θ < max (TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x) 0}
  have hsub : {ω | PartitionEvent ω ∧ ∃ x ∈ A.vertices,
      n ≤ (partitionCube ω x).scale} ⊆ ⋃ x ∈ A.toIntegerCube.vertices, E x := by
    intro ω hω
    obtain ⟨hP, x, hx, hscale⟩ := hω
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨(A.mem_toIntegerCube_vertices x).2 hx, ?_⟩⟩
    change t * θ < max (TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x) 0
    rw [htθ]
    have hlarge : (3 : ℝ) ^ (n - 1) < (3 : ℝ) ^ (partitionCube ω x).scale :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [← stoppingSize_goodCubes_eq hP x] at hlarge
    exact hlarge.trans_le (le_max_left _ _)
  calc
    latticeBondLaw d p {ω | PartitionEvent ω ∧ ∃ x ∈ A.vertices,
        n ≤ (partitionCube ω x).scale} ≤
        latticeBondLaw d p (⋃ x ∈ A.toIntegerCube.vertices, E x) := measure_mono hsub
    _ ≤ ∑ x ∈ A.toIntegerCube.vertices, latticeBondLaw d p (E x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ A.toIntegerCube.vertices, ENNReal.ofReal (Real.exp (-t)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa only [E, Real.rpow_one] using htail x t ht
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, t]


/-- When the cap dominates the logarithmic cube volume, the large-cell
probability has an exponential bound without a volume prefactor. -/
theorem exists_measure_large_partitionCube_le_exp [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (A : TriadicCube d) (n : ℕ),
      n < A.scale → K * A.scale ≤ (3 : ℝ) ^ n →
      latticeBondLaw d p {ω | PartitionEvent ω ∧ ∃ x ∈ A.vertices,
        n ≤ (partitionCube ω x).scale} ≤
        ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n)) := by
  obtain ⟨θ, hθ, htail⟩ := exists_measure_large_partitionCube_le hd hpc
  let K : ℝ := 2 + 3 * θ + 6 * θ * (d : ℝ) * Real.log 3
  let c : ℝ := 1 / (6 * θ)
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hterm : 0 ≤ 6 * θ * (d : ℝ) * Real.log 3 := by positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hK2 : 2 ≤ K := by dsimp [K]; linarith
  have hKθ : 3 * θ ≤ K := by dsimp [K]; linarith
  have hKlog : 6 * θ * (d : ℝ) * Real.log 3 ≤ K := by dsimp [K]; linarith
  refine ⟨K, c, hK, by dsimp [c]; positivity, ?_⟩
  intro A n hnA hKm
  have hm : (1 : ℝ) ≤ A.scale := by exact_mod_cast (show 1 ≤ A.scale by omega)
  have hKle : K ≤ K * (A.scale : ℝ) := by
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hm)]
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    norm_num at hKm
    linarith
  have hpow : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
    calc (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
      _ = _ := by rw [pow_succ]; ring
  have hthreshold : θ ≤ (3 : ℝ) ^ (n - 1) := by
    have h := hKθ.trans (hKle.trans hKm)
    rw [hpow] at h
    linarith
  have hbudget : (d : ℝ) * (A.scale : ℝ) * Real.log 3 ≤ (3 : ℝ) ^ n / (6 * θ) := by
    apply (le_div_iff₀ (show (0 : ℝ) < 6 * θ by positivity)).2
    have h := mul_le_mul_of_nonneg_right hKlog (Nat.cast_nonneg A.scale)
    nlinarith only [h, hKm]
  have hvol : (A.toIntegerCube.vertices.card : ℝ) =
      Real.exp ((d : ℝ) * (A.scale : ℝ) * Real.log 3) := by
    rw [IntegerCube.card_vertices]
    change ((((3 ^ A.scale : ℕ) ^ d : ℕ)) : ℝ) = _
    push_cast
    rw [show (d : ℝ) * (A.scale : ℝ) * Real.log 3 =
      (d : ℝ) * ((A.scale : ℝ) * Real.log 3) by ring,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hfactor : (3 : ℝ) ^ (n - 1) / θ = 2 * ((3 : ℝ) ^ n / (6 * θ)) := by
    rw [hpow]
    field_simp [hθ.ne']; ring
  have hc : c * (3 : ℝ) ^ n = (3 : ℝ) ^ n / (6 * θ) := by dsimp [c]; ring
  refine (htail A n hn hthreshold).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hvol, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [hfactor]
  nlinarith only [hbudget, hc]

end Rigidity.Percolation
