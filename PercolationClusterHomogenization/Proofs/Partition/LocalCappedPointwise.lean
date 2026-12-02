import PercolationClusterHomogenization.Proofs.Partition.LocalCappedPartition
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuLocal

/-!
# Pointwise discrepancy of local capped partition cubes

At a vertex with a coordinate margin from the complement of the localization
region, the global and local capped cubes agree except with small probability.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- A coordinate margin controls the discrepancy between the global and local
capped partition cubes at one vertex. -/
theorem measure_cappedCube_ne_localCappedPartitionCube_le (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ] (U : Set (Vertex d))
    (x : Vertex d) (n j : ℕ) (hj : 3 ≤ j)
    (hdist : ∀ y ∉ U, ∃ i, (3 : ℤ) ^ j ≤ |x i - y i|)
    (C : ℝ≥0∞) (b c : ℝ) (hb : 1 < b) (hc : 0 < c)
    (hprob : ∀ T : TriadicCube d,
      μ {ω | T ∉ TriadicCube.goodCubes ω} ≤
        C * ENNReal.ofReal (Real.exp (-c * b ^ T.scale))) :
    μ {ω | TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x ≠
      localCappedPartitionCube ω U n x} ≤
      max 1 (C * ∑' k : ℕ, ENNReal.ofReal (Real.exp (-c * (b - 1))) ^ k) *
        (31 : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((-c * b ^ (j - 3 + 1)) / d)) := by
  let A : TriadicCube d := ⟨0, x⟩
  have hxA : x ∈ A.vertices := by
    intro i
    change |2 * (x i - (3 : ℤ) ^ 0 * x i)| < (3 : ℤ) ^ 0
    simp
  have hVA : ({x} : Set (Vertex d)) ⊆ A.vertices := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hxA
  have hcomm (G : Set (TriadicCube d)) :
      TriadicCube.capped (TriadicCube.localGoodCentered G U) n =
        TriadicCube.localGoodCentered (TriadicCube.capped G n) U := by
    ext T
    simp only [TriadicCube.capped, TriadicCube.localGoodCentered, Set.mem_union, Set.mem_setOf_eq]
    tauto
  have hcap (T : TriadicCube d) :
      μ {ω | T ∉ TriadicCube.capped (TriadicCube.goodCubes ω) n} ≤
        C * ENNReal.ofReal (Real.exp (-c * b ^ T.scale)) := by
    refine (measure_mono ?_).trans (hprob T)
    intro ω hω hT
    exact hω (TriadicCube.subset_capped (TriadicCube.goodCubes ω) n hT)
  have hbound := TriadicCube.measure_localGoodCentered_stopping_discrepancy_le hd μ
    (fun ω => TriadicCube.capped (TriadicCube.goodCubes ω) n) U A {x} hVA j hj
    (fun z hz y hy => by simpa only [Set.mem_singleton_iff.mp hz] using hdist y hy)
    C b c hb hc hcap
  have hcount : (2 * 3 ^ (A.scale - (j - 3 + 1)) + 29 : ℕ) = 31 := by
    simp [A]
  rw [hcount] at hbound
  refine (measure_mono ?_).trans hbound
  intro ω hne
  have hQ := TriadicCube.cappedCube_spec (TriadicCube.goodCubes ω) n x
  have hR := TriadicCube.cappedCube_spec
    (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n x
  rw [hcomm (TriadicCube.goodCubes ω)] at hR
  exact ⟨x, Set.mem_singleton x, _, _, hQ.1, hR.1, hQ.2, hR.2, hne⟩

/-- A global partition cube and the local capped cube differ at an interior
vertex with exponentially small probability. -/
theorem exists_measure_partitionCube_ne_localCappedPartitionCube_pointwise_le_exp
    [NeZero d] (hd : 2 ≤ d) {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (U : Set (Vertex d)) (x : Vertex d) (n : ℕ),
      3 ≤ n → (∀ y ∉ U, ∃ i, (3 : ℤ) ^ n ≤ |x i - y i|) →
      latticeBondLaw d p {ω | PartitionEvent ω ∧
        partitionCube ω x ≠ localCappedPartitionCube ω U n x} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ n)) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hglobal⟩ := exists_measure_ne_cappedCube_goodCubes_le hd hpc
  obtain ⟨C₂, c₂, hC₂, hc₂, hgood⟩ := exists_measure_not_mem_goodCubes_le hd hpc
  let S : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (Real.exp (-c₂ * ((3 : ℝ) - 1))) ^ k
  let D : ℝ≥0∞ := max 1 (ENNReal.ofReal C₂ * S)
  let W : ℝ := max 1 (max C₁.toReal D.toReal)
  let c : ℝ := min c₁ (c₂ / (9 * (d : ℝ)))
  let C : ℝ := ((31 : ℝ) ^ d + 31) * W
  have hd₀ : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hS : S ≠ ∞ := stretched_exp_geometric_sum_ne_top 3 c₂ (by norm_num) hc₂
  have hD : D ≠ ∞ := by
    dsimp only [D]
    apply ne_of_lt
    rw [max_lt_iff]
    exact ⟨by simp, lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)⟩
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₁W : C₁ ≤ ENNReal.ofReal W := by
    rw [← ENNReal.ofReal_toReal hC₁]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
  have hDW : D ≤ ENNReal.ofReal W := by
    rw [← ENNReal.ofReal_toReal hD]
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
  have hc : 0 < c := by dsimp [c]; exact lt_min hc₁ (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  have hprob (T : TriadicCube d) :
      latticeBondLaw d p {ω | T ∉ TriadicCube.goodCubes ω} ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal (Real.exp (-c₂ * (3 : ℝ) ^ T.scale)) := by
    rw [← ENNReal.ofReal_mul hC₂]
    exact hgood T
  refine ⟨C, c, hC, hc, ?_⟩
  intro U x n hn hdist
  let A : TriadicCube d := ⟨0, x⟩
  have hxA : x ∈ A.vertices := by
    intro i
    change |2 * (x i - (3 : ℤ) ^ 0 * x i)| < (3 : ℤ) ^ 0
    simp
  let E₁ : Set (Configuration d) := {ω | ∃ y ∈ A.vertices, ∃ Q : TriadicCube d,
    y ∈ Q.vertices ∧ Q.IsMaximalStopping (TriadicCube.goodCubes ω) ∧
      Q ≠ TriadicCube.cappedCube (TriadicCube.goodCubes ω) n y}
  let E₂ : Set (Configuration d) := {ω |
    TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x ≠ localCappedPartitionCube ω U n x}
  have hsub : {ω | PartitionEvent ω ∧
      partitionCube ω x ≠ localCappedPartitionCube ω U n x} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    obtain ⟨hP, hne⟩ := hω
    by_cases h : partitionCube ω x = TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x
    · right
      change TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x ≠
        localCappedPartitionCube ω U n x
      rw [← h]
      exact hne
    · left
      exact ⟨x, hxA, _, (partitionCube_spec hP x).1, (partitionCube_spec hP x).2, h⟩
  have hglobal' : latticeBondLaw d p E₁ ≤ ((31 ^ d : ℕ) : ℝ≥0∞) * C₁ *
      ENNReal.ofReal (Real.exp (-c₁ * (3 : ℝ) ^ n)) := by
    simpa only [E₁, A, Nat.zero_sub, pow_zero, Nat.reduceMul, Nat.reduceAdd] using hglobal A n
  have hlocal : latticeBondLaw d p E₂ ≤ D * 31 *
      ENNReal.ofReal (Real.exp ((-c₂ * (3 : ℝ) ^ (n - 3 + 1)) / d)) := by
    exact measure_cappedCube_ne_localCappedPartitionCube_le hd₀ (latticeBondLaw d p)
      U x n n hn hdist (ENNReal.ofReal C₂) 3 c₂ (by norm_num) hc₂ hprob
  have hpows : (3 : ℝ) ^ n = 9 * (3 : ℝ) ^ (n - 3 + 1) := by
    calc (3 : ℝ) ^ n = (3 : ℝ) ^ ((n - 3 + 1) + 2) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num; ring
  let Z : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n))
  have hz₁ : ENNReal.ofReal (Real.exp (-c₁ * (3 : ℝ) ^ n)) ≤ Z := by
    dsimp only [Z]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left c₁ (c₂ / (9 * (d : ℝ)))))
      (show (0 : ℝ) ≤ 3 ^ n by positivity)]
  have hz₂ : ENNReal.ofReal (Real.exp ((-c₂ * (3 : ℝ) ^ (n - 3 + 1)) / d)) ≤ Z := by
    dsimp only [Z]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have heq : (-c₂ * (3 : ℝ) ^ (n - 3 + 1)) / d =
        -(c₂ / (9 * (d : ℝ))) * (3 : ℝ) ^ n := by
      rw [hpows]
      field_simp
    rw [heq]
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right c₁ (c₂ / (9 * (d : ℝ)))))
      (show (0 : ℝ) ≤ 3 ^ n by positivity)]
  calc latticeBondLaw d p {ω | PartitionEvent ω ∧
      partitionCube ω x ≠ localCappedPartitionCube ω U n x} ≤
        latticeBondLaw d p E₁ + latticeBondLaw d p E₂ :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ((31 ^ d : ℕ) : ℝ≥0∞) * C₁ *
        ENNReal.ofReal (Real.exp (-c₁ * (3 : ℝ) ^ n)) +
        D * 31 * ENNReal.ofReal (Real.exp ((-c₂ * (3 : ℝ) ^ (n - 3 + 1)) / d)) :=
      add_le_add hglobal' hlocal
    _ ≤ ((31 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal W * Z + ENNReal.ofReal W * 31 * Z := by
      gcongr
    _ = ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ n)) := by
      dsimp only [C, Z]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_ofNat]
      push_cast
      ring

/-- The global and local capped partition cubes agree on a finite set of
interior vertices outside an exponentially unlikely event. -/
theorem exists_measure_partitionCube_ne_localCappedPartitionCube_finset_le_exp
    [NeZero d] (hd : 2 ≤ d) {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n m : ℕ) (U : Set (Vertex d))
      (V : Finset (Vertex d)), n < m → K * m ≤ (3 : ℝ) ^ n →
      V.card ≤ 3 ^ (d * m) →
      (∀ x ∈ V, ∀ y ∉ U, ∃ i, (3 : ℤ) ^ n ≤ |x i - y i|) →
      latticeBondLaw d p {ω | PartitionEvent ω ∧ ∃ x ∈ V,
        partitionCube ω x ≠ localCappedPartitionCube ω U n x} ≤
        ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n)) := by
  classical
  obtain ⟨C₀, c₀, hC₀, hc₀, hpoint⟩ :=
    exists_measure_partitionCube_ne_localCappedPartitionCube_pointwise_le_exp hd hpc
  let L : ℝ := max 1 C₀
  let K : ℝ := 10 + 2 * ((d : ℝ) * Real.log 3 + Real.log L) / c₀
  let c : ℝ := c₀ / 2
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCL : C₀ ≤ L := le_max_right _ _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (le_max_left _ _)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hterm : 0 ≤ 2 * ((d : ℝ) * Real.log 3 + Real.log L) / c₀ := by positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hK10 : 10 ≤ K := by dsimp [K]; linarith
  have hKlog : 2 * ((d : ℝ) * Real.log 3 + Real.log L) / c₀ ≤ K := by dsimp [K]; linarith
  refine ⟨K, c, hK, by dsimp [c]; positivity, ?_⟩
  intro n m U V hnm hKm hV hdist
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hKle : K ≤ K * (m : ℝ) := by
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hm)]
  have hn : 3 ≤ n := by
    by_contra h
    have hn2 : n ≤ 2 := by omega
    have hp : (3 : ℝ) ^ n ≤ 9 := by
      calc (3 : ℝ) ^ n ≤ (3 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hn2
        _ = 9 := by norm_num
    linarith
  have hlogm : Real.log L ≤ Real.log L * m := by
    nlinarith [mul_nonneg hlog (sub_nonneg.mpr hm)]
  have hbudget : Real.log L + (d : ℝ) * m * Real.log 3 ≤ c₀ / 2 * (3 : ℝ) ^ n := by
    have h := mul_le_mul_of_nonneg_right hKlog (Nat.cast_nonneg m)
    have h' := mul_le_mul_of_nonneg_left (h.trans hKm) hc₀.le
    have he : c₀ * (2 * ((d : ℝ) * Real.log 3 + Real.log L) / c₀ * (m : ℝ)) =
        2 * ((d : ℝ) * Real.log 3 + Real.log L) * m := by field_simp
    rw [he] at h'
    nlinarith only [h', hlogm]
  let E (x : Vertex d) : Set (Configuration d) := {ω | PartitionEvent ω ∧
    partitionCube ω x ≠ localCappedPartitionCube ω U n x}
  have hsub : {ω | PartitionEvent ω ∧ ∃ x ∈ V,
      partitionCube ω x ≠ localCappedPartitionCube ω U n x} ⊆ ⋃ x ∈ V, E x := by
    intro ω hω
    obtain ⟨hP, x, hx, hne⟩ := hω
    exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hx, ⟨hP, hne⟩⟩⟩
  have hcard : (V.card : ℝ≥0∞) ≤ ((3 ^ (d * m) : ℕ) : ℝ≥0∞) := by exact_mod_cast hV
  have hvol : (((3 ^ (d * m) : ℕ)) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * (m : ℝ) * Real.log 3)) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    rw [Nat.mul_comm d m, pow_mul,
      show (d : ℝ) * (m : ℝ) * Real.log 3 =
        (d : ℝ) * ((m : ℝ) * Real.log 3) by ring,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hpoint' (x : Vertex d) (hx : x ∈ V) : latticeBondLaw d p (E x) ≤
      ENNReal.ofReal (L * Real.exp (-c₀ * (3 : ℝ) ^ n)) := by
    exact (hpoint U x n hn (hdist x hx)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCL (Real.exp_pos _).le))
  calc latticeBondLaw d p {ω | PartitionEvent ω ∧ ∃ x ∈ V,
      partitionCube ω x ≠ localCappedPartitionCube ω U n x} ≤
        latticeBondLaw d p (⋃ x ∈ V, E x) := measure_mono hsub
    _ ≤ ∑ x ∈ V, latticeBondLaw d p (E x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ V, ENNReal.ofReal (L * Real.exp (-c₀ * (3 : ℝ) ^ n)) := by
      exact Finset.sum_le_sum fun x hx => hpoint' x hx
    _ = (V.card : ℝ≥0∞) * ENNReal.ofReal (L * Real.exp (-c₀ * (3 : ℝ) ^ n)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((3 ^ (d * m) : ℕ)) : ℝ≥0∞) *
        ENNReal.ofReal (L * Real.exp (-c₀ * (3 : ℝ) ^ n)) := mul_le_mul' hcard le_rfl
    _ = ENNReal.ofReal (L * Real.exp ((d : ℝ) * (m : ℝ) * Real.log 3 +
          -c₀ * (3 : ℝ) ^ n)) := by
      rw [hvol, ← ENNReal.ofReal_mul (by positivity), Real.exp_add]
      congr 1
      ring
    _ = ENNReal.ofReal (Real.exp (Real.log L + ((d : ℝ) * (m : ℝ) * Real.log 3 +
          -c₀ * (3 : ℝ) ^ n))) := by simp only [Real.exp_add, Real.exp_log hL]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by dsimp [c]; linarith [hbudget]))

end Rigidity.Percolation
