import PercolationClusterHomogenization.Proofs.Cluster.GeneralMeyersPartition
import PercolationClusterHomogenization.Proofs.Density.ClusterDensityFromDarioGu
import PercolationClusterHomogenization.Proofs.Density.ScaleInputsFaithful
import PercolationClusterHomogenization.Proofs.Partition.Measurability

/-!
# Mesoscopic boxes for the boundary Meyers estimate
-/

namespace Rigidity.Proofs.Cluster.GeneralDim

open MeasureTheory Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.S2
open scoped Classical ENNReal

variable {d : ℕ}

/-- The local cluster geometries on every scale between the cutoff and the main cube. -/
def DirichletMeyersBoxes (CG : ℝ) (ω : Configuration d) (n m : ℕ) : Prop :=
  (∀ z ∈ enl 1 m (0 : Vertex d), (partitionCube ω z).scale + 1 ≤ n) ∧
    ∀ k ∈ Icc n m, ∀ y ∈ enl 1 m (0 : Vertex d),
      ∑ z ∈ enl 1 k y, partitionReach ω z ^ (2 * d * (d + 2)) ≤
        ENNReal.ofReal CG * 3 ^ ((k + 1) * d)

/-- The reach of the partition at a specified vertex is measurable. -/
theorem measurable_partitionReach_at (z : Vertex d) :
    Measurable fun ω : Configuration d => partitionReach ω z := by
  have h (ω : Configuration d) :
      partitionReach ω z = ⨆ Q : TriadicCube d, if Q.IsMaximalStopping (TriadicCube.goodCubes ω) ∧
        z ∈ (Q.thicken 3).vertices then (3 : ℝ≥0∞) ^ Q.scale else 0 := by
    unfold partitionReach
    congr with Q
    by_cases h : Q.IsMaximalStopping (TriadicCube.goodCubes ω) ∧ z ∈ (Q.thicken 3).vertices <;>
      simp [h]
  simp_rw [h]
  exact Measurable.iSup fun Q => Measurable.ite
    (measurableSet_setOf.2 ((measurableSet_setOf.1 Q.measurableSet_isMaximalStopping_goodCubes).and
      measurable_const)) measurable_const measurable_const

private theorem measurableSet_large_partition_scale (n : ℕ) (z : Vertex d) :
    MeasurableSet {ω : Configuration d | PartitionEvent ω ∧ n ≤ (partitionCube ω z).scale} := by
  have heq : {ω : Configuration d | PartitionEvent ω ∧ n ≤ (partitionCube ω z).scale} =
      ⋃ Q : TriadicCube d, ⋃ (_ : n ≤ Q.scale), {ω | PartitionEvent ω ∧ partitionCube ω z = Q} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hP, hQ⟩
      exact ⟨partitionCube ω z, hQ, hP, rfl⟩
    · rintro ⟨Q, hQ, hP, rfl⟩
      exact ⟨hP, hQ⟩
  rw [heq]
  exact MeasurableSet.iUnion fun Q => MeasurableSet.iUnion fun _ => measurableSet_partitionCube_eq z Q

private def badDirichletMeyersSize (d n m : ℕ) : Set (Configuration d) :=
  ⋃ z ∈ enl 1 m (0 : Vertex d), {ω | PartitionEvent ω ∧ n ≤ (partitionCube ω z).scale}

private def badDirichletMeyersReach (d : ℕ) (CG : ℝ) (n m : ℕ) : Set (Configuration d) :=
  ⋃ k ∈ Icc n m, ⋃ y ∈ enl 1 m (0 : Vertex d),
    {ω | ENNReal.ofReal CG * 3 ^ ((k + 1) * d) <
      ∑ z ∈ enl 1 k y, partitionReach ω z ^ (2 * d * (d + 2))}

private theorem measurableSet_badDirichletMeyersReach (CG : ℝ) (n m : ℕ) :
    MeasurableSet (badDirichletMeyersReach d CG n m) := by
  apply Finset.measurableSet_biUnion
  intro k _
  apply Finset.measurableSet_biUnion
  intro y _
  exact measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun z _ => (measurable_partitionReach_at z).pow_const _)

private theorem dirichletMeyersBoxes_of_notMem {CG : ℝ} {ω : Configuration d} (hP : PartitionEvent ω)
    {n m : ℕ} (hSize : ω ∉ badDirichletMeyersSize d n m)
    (hReach : ω ∉ badDirichletMeyersReach d CG n m) :
    DirichletMeyersBoxes CG ω n m := by
  constructor
  · intro z hz
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h => hSize
      (Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨hz, hP, h⟩⟩))
  · intro k hk y hy
    exact le_of_not_gt fun h => hReach
      (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hy, h⟩⟩⟩⟩)

private theorem summable_for_dirichlet_minimal_scale {K a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    Summable fun n : ℕ =>
      K * Real.exp (-a * ((3 : ℝ) ^ n) ^ τ) * Real.exp (((3 : ℝ) ^ (n + 1)) ^ (τ / 2)) := by
  let t : ℝ := (τ / 2) * Real.log 3
  have ht : 0 < t := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have h := (summable_exp_mul_sub_sq ((3 : ℝ) ^ (τ / 2)) a t ha ht).mul_left K
  refine h.congr fun n => ?_
  have hp : ((3 : ℝ) ^ n) ^ τ = Real.exp (t * n) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), sq, ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  have hs : (((3 : ℝ) ^ (n + 1)) ^ (τ / 2)) = (3 : ℝ) ^ (τ / 2) * Real.exp (t * n) := by
    simpa only [one_mul, mul_one] using scale_exponent_eq (s := τ / 2) (L := 1) zero_le_one n
  rw [hp, hs]
  change K * Real.exp ((3 : ℝ) ^ (τ / 2) * Real.exp (t * n) - a * Real.exp (t * n) ^ 2) = _
  rw [sub_eq_add_neg, Real.exp_add]
  ring_nf

set_option maxHeartbeats 400000 in
/-- All the mesoscopic triples needed between scales n and J n satisfy the partition bounds
above one random scale for n. -/
theorem exists_dirichletMeyersBoxes_minimalScale [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (J : ℕ), 0 < J →
      ∃ s Θ : ℝ, 0 < s ∧ 0 < Θ ∧ ∃ X : Configuration d → ℝ,
        Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧ IsOsBond d p X s Θ ∧
          (∀ᵐ ω ∂latticeBondLaw d p, PartitionEvent ω ∧
            ∀ n : ℕ, X ω ≤ (3 : ℝ) ^ n → DirichletMeyersBoxes CG ω n (J * n)) := by
  obtain ⟨CG, hCG, K₁, b, hK₁, hb, hReach⟩ := exists_measure_sum_reach_enl_gt_le hd hpc
  obtain ⟨a, ha, hSize⟩ := exists_measure_partitionCube_scale_ge_le hd hpc
  let τ := rhConcExp d
  have hτ : 0 < τ := rhConcExp_pos d
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  let K : ℝ := max 2 K₁
  have hK : 0 ≤ K := zero_le_two.trans (le_max_left _ _)
  let μ := latticeBondLaw d p
  let F (n : ℕ) : ℝ := K * Real.exp (-c * ((3 : ℝ) ^ n) ^ τ)
  have hF (n : ℕ) : 0 ≤ F n := mul_nonneg hK (Real.exp_pos _).le
  have hS (n : ℕ) (z : Vertex d) :
      μ {ω | PartitionEvent ω ∧ n ≤ (partitionCube ω z).scale} ≤ ENNReal.ofReal (F n) := by
    refine (measure_mono ?_).trans ((hSize n z).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact fun ω h => ⟨h.1, h.2.trans (Nat.le_add_right _ _)⟩
    dsimp only [F]
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hK
    have hPow : ((3 : ℝ) ^ n) ^ τ ≤ (3 : ℝ) ^ n := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n)) (rhConcExp_le_one d)
    have h := mul_le_mul (min_le_left a b) hPow (Real.rpow_nonneg (by positivity) _) ha.le
    linarith only [h]
  have hR {n k : ℕ} (h : n ≤ k) (y : Vertex d) :
      μ {ω | ENNReal.ofReal CG * 3 ^ ((k + 1) * d) <
          ∑ z ∈ enl 1 k y, partitionReach ω z ^ (2 * d * (d + 2))} ≤ ENNReal.ofReal (F n) := by
    refine (hReach k y).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [F]
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hK
    have hPow : ((3 : ℝ) ^ n) ^ τ ≤ ((3 : ℝ) ^ k) ^ τ :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) h) hτ.le
    have h := mul_le_mul (min_le_right a b) hPow (Real.rpow_nonneg (by positivity) _) hb.le
    linarith only [h]
  refine ⟨CG, hCG, fun J hJ => ?_⟩
  let Bad (n : ℕ) := badDirichletMeyersSize d n (J * n) ∪ badDirichletMeyersReach d CG n (J * n)
  have hBadMeas (n : ℕ) : MeasurableSet (Bad n) :=
    (Finset.measurableSet_biUnion _ fun z _ => measurableSet_large_partition_scale n z).union
      (measurableSet_badDirichletMeyersReach CG n (J * n))
  obtain ⟨H, hH, hTail⟩ := exists_card_enl_mul_exp_le_exp (d := J * (d + 1)) hc hτ
  let g (n : ℕ) := K * H * Real.exp (-(c / 2) * ((3 : ℝ) ^ n) ^ τ)
  have hg (n : ℕ) : 0 ≤ g n := mul_nonneg (mul_nonneg hK hH) (Real.exp_pos _).le
  have hBad (n : ℕ) : μ (Bad n) ≤ ENNReal.ofReal (g n) := by
    let m := J * n
    let B := enl 1 m (0 : Vertex d)
    have hBoundSize : μ (badDirichletMeyersSize d n m) ≤ ENNReal.ofReal (B.card * F n) := by
      refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun z _ => hS n z).trans_eq ?_)
      rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hBoundReach : μ (badDirichletMeyersReach d CG n m) ≤
        ENNReal.ofReal ((Icc n m).card * (B.card * F n)) := by
      refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum
        (g := fun _ => ENNReal.ofReal (B.card * F n)) fun k hk => ?_).trans_eq ?_)
      · refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun y _ =>
          hR (mem_Icc.1 hk).1 y).trans_eq ?_)
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      · rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg ((Icc n m).card)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg B.card), ENNReal.ofReal_natCast]
    have hUnion : μ (Bad n) ≤ ENNReal.ofReal ((1 + (Icc n m).card) * (B.card * F n)) := by
      refine (measure_union_le _ _).trans ((add_le_add hBoundSize hBoundReach).trans_eq ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (hF n))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hF n)))]
      congr 1
      ring
    have hCount : 1 + ((Icc n m).card : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
      exact_mod_cast (show 1 + (Icc n m).card ≤ (3 : ℕ) ^ (m + 1) from
        calc
          _ ≤ m + 2 := by rw [Nat.card_Icc]; omega
          _ ≤ _ := Nat.succ_le_of_lt (Nat.lt_pow_self (n := m + 1) (by norm_num)))
    have hMulCount : (1 + ((Icc n m).card : ℝ)) * B.card ≤
        ((3 : ℝ) ^ (n + 1)) ^ (J * (d + 1)) := by
      rw [show B = enl 1 m (0 : Vertex d) from rfl, card_enl]
      refine (mul_le_mul_of_nonneg_right hCount (by positivity)).trans ?_
      rw [← pow_succ', ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
      refine pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ?_)
      dsimp [m]
      rw [Nat.add_mul, Nat.mul_comm n J]
      omega
    exact hUnion.trans (ENNReal.ofReal_le_ofReal (calc
      _ = (1 + ((Icc n m).card : ℝ)) * B.card * F n := by ring
      _ ≤ ((3 : ℝ) ^ (n + 1)) ^ (J * (d + 1)) * F n :=
        mul_le_mul_of_nonneg_right hMulCount (hF n)
      _ = K * (((3 : ℝ) ^ (n + 1)) ^ (J * (d + 1)) *
        Real.exp (-c * ((3 : ℝ) ^ n) ^ τ)) := by dsimp [F]; ring
      _ ≤ g n := (mul_le_mul_of_nonneg_left (hTail n) hK).trans_eq (by dsimp [g]; ring)))
  let s := τ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hSum : Summable fun n => g n * Real.exp ((1 * 3 ^ (n + 1)) ^ s) := by
    simpa only [g, s, one_mul] using
      summable_for_dirichlet_minimal_scale (K := K * H) (by positivity : 0 < c / 2) hτ
  obtain ⟨X, hXm, hX₀, hInt, hExp, hX⟩ := exists_minimalScale_of_summable μ Bad hBadMeas
    (L := 1) one_pos g hg hBad hSum
  let B := Real.exp ((1 : ℝ) ^ s) + ∑' n, g n * Real.exp ((1 * 3 ^ (n + 1)) ^ s)
  have hB : 1 ≤ B := (Real.one_le_exp (Real.rpow_nonneg zero_le_one _)).trans
    (le_add_of_nonneg_right (tsum_nonneg fun n => mul_nonneg (hg n) (Real.exp_pos _).le))
  have hBeq : (fun ω => Real.exp (Real.rpow (max (X ω / 1) 0) s)) =
      fun ω => Real.exp (X ω ^ s) := by
    funext ω
    rw [div_one, max_eq_left (hX₀ ω)]
    rfl
  have hOs := isOsBond_of_integral_le (d := d) (p := p) (X := X) (θ := 1) hs hB
    (by rwa [hBeq]) (by rwa [hBeq])
  refine ⟨s, 1 * B ^ (1 / s), hs, by positivity, X, hXm, hX₀, hOs, ?_⟩
  filter_upwards [(partition_estimates hd hpc).1, hX] with ω hP hω
  obtain ⟨N, hN, hGood⟩ := hω
  refine ⟨hP, fun n hn => ?_⟩
  have hNn : N ≤ n := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
    (by simpa only [hN, one_mul] using hn)
  have hg := hGood n hNn
  exact dirichletMeyersBoxes_of_notMem hP
    (fun hs => hg (Or.inl hs)) (fun hr => hg (Or.inr hr))

end Rigidity.Proofs.Cluster.GeneralDim
