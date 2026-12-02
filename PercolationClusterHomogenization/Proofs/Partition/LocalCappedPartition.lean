import PercolationClusterHomogenization.Proofs.Partition.GoodCubesLocal
import PercolationClusterHomogenization.Proofs.Partition.AlmostSure
import PercolationClusterHomogenization.Percolation.TriadicStretchedTail
import PercolationClusterHomogenization.Percolation.TriadicBoundary
import PercolationClusterHomogenization.Proofs.Partition.Finer
import PercolationClusterHomogenization.Proofs.Partition.PartitionCube
import PercolationClusterHomogenization.Proofs.Percolation.TriadicCappedPartition
import PercolationClusterHomogenization.Proofs.Percolation.PlanarNuStationarity

/-!
# Local capped partition cubes

The stopping partition of the localized good cubes, capped at an independent
scale, is measurable in the local edge environment and refines the global
partition wherever the latter exists.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The capped stopping cube of the good-cube family localized to `U`. -/
noncomputable def localCappedPartitionCube (ω : Configuration d) (U : Set (Vertex d))
    (n : ℕ) (x : Vertex d) : TriadicCube d :=
  TriadicCube.cappedCube (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n x

/-- Every vertex lies in its local capped partition cube. -/
theorem mem_localCappedPartitionCube (ω : Configuration d) (U : Set (Vertex d))
    (n : ℕ) (x : Vertex d) : x ∈ (localCappedPartitionCube ω U n x).vertices :=
  (TriadicCube.cappedCube_spec _ n x).1

/-- A local capped partition cube has scale at most the cap. -/
theorem localCappedPartitionCube_scale_le (ω : Configuration d) (U : Set (Vertex d))
    (n : ℕ) (x : Vertex d) : (localCappedPartitionCube ω U n x).scale ≤ n :=
  TriadicCube.scale_cappedCube_le _ n x

/-- The fiber of the local capped partition cube is measurable in the local edge environment. -/
theorem measurableSet_localCappedPartitionCube_eq (U : Set (Vertex d)) (n : ℕ)
    (x : Vertex d) (Q : TriadicCube d) :
    MeasurableSet[localEdgeSigma U] {ω : Configuration d | localCappedPartitionCube ω U n x = Q} := by
  letI : MeasurableSpace (Configuration d) := localEdgeSigma U
  have hlocal (T : TriadicCube d) :
      MeasurableSet {ω : Configuration d | T ∈ TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U} := by
    refine TriadicCube.measurableSet_mem_localGoodCentered (fun ω => TriadicCube.goodCubes ω) U ?_ T
    intro R hR
    have h := localEdgeSigma_mono hR _ (R.measurableSet_not_mem_goodCubes_localEdge)
    simpa only [Set.compl_setOf, not_not] using h.compl
  have hcap (T : TriadicCube d) :
      MeasurableSet {ω : Configuration d |
        T ∈ TriadicCube.capped (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n} := by
    change MeasurableSet ({ω : Configuration d |
      T ∈ TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U} ∪
      {ω : Configuration d | n ≤ T.scale})
    exact (hlocal T).union (MeasurableSet.const _)
  have hstop : MeasurableSet {ω : Configuration d |
      Q.IsMaximalStopping (TriadicCube.capped
        (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n)} :=
    TriadicCube.measurableSet_isMaximalStopping
      (fun ω => TriadicCube.capped (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n)
      hcap Q
  have heq : {ω : Configuration d | localCappedPartitionCube ω U n x = Q} =
      {ω | x ∈ Q.vertices ∧ Q.IsMaximalStopping (TriadicCube.capped
        (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have hs := TriadicCube.cappedCube_spec (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n x
      change TriadicCube.cappedCube (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n x = Q at h
      rwa [h] at hs
    · rintro ⟨hx, hQ⟩
      exact TriadicCube.cappedCube_eq hx hQ
  rw [heq]
  exact measurableSet_setOf.2 (measurable_const.and (measurableSet_setOf.1 hstop))

/-- On the partition event, the local capped cell is contained in the global cell. -/
theorem localCappedPartitionCube_vertices_subset_partitionCube {ω : Configuration d}
    (hP : PartitionEvent ω) (U : Set (Vertex d)) (n : ℕ) (x : Vertex d) :
    (localCappedPartitionCube ω U n x).vertices ⊆ (partitionCube ω x).vertices := by
  have hsub : TriadicCube.goodCubes ω ⊆ TriadicCube.capped
      (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U) n :=
    (TriadicCube.subset_localGoodCentered (TriadicCube.goodCubes ω) U).trans
      (TriadicCube.subset_capped _ n)
  exact TriadicCube.IsMaximalStopping.vertices_subset_of_subset hsub
    (partitionCube_spec hP x).2 (partitionCube_spec hP x).1
    (TriadicCube.cappedCube_spec _ n x).2 (TriadicCube.cappedCube_spec _ n x).1


/-- The local and global capped cells agree in the interior except on an event
controlled by the original bad-cube probabilities. -/
theorem measure_localCappedPartitionCube_ne_cappedCube_le (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ] (A : TriadicCube d)
    (n j : ℕ) (hj : 3 ≤ j) (C : ℝ≥0∞) (b c : ℝ) (hb : 1 < b) (hc : 0 < c)
    (hprob : ∀ T : TriadicCube d,
      μ {ω | T ∉ TriadicCube.goodCubes ω} ≤
        C * ENNReal.ofReal (Real.exp (-c * b ^ T.scale))) :
    μ {ω | ∃ x ∈ A.boundaryInterior j,
      TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x ≠
        localCappedPartitionCube ω A.vertices n x} ≤
      max 1 (C * ∑' k : ℕ, ENNReal.ofReal (Real.exp (-c * (b - 1))) ^ k) *
        ((2 * 3 ^ (A.scale - (j - 3 + 1)) + 29 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp ((-c * b ^ (j - 3 + 1)) / d)) := by
  have hcomm (G : Set (TriadicCube d)) :
      TriadicCube.capped (TriadicCube.localGoodCentered G A.vertices) n =
        TriadicCube.localGoodCentered (TriadicCube.capped G n) A.vertices := by
    ext T
    simp only [TriadicCube.capped, TriadicCube.localGoodCentered, Set.mem_union, Set.mem_setOf_eq]
    tauto
  have hcap (T : TriadicCube d) :
      μ {ω | T ∉ TriadicCube.capped (TriadicCube.goodCubes ω) n} ≤
        C * ENNReal.ofReal (Real.exp (-c * b ^ T.scale)) := by
    refine (measure_mono ?_).trans (hprob T)
    intro ω hω hT
    exact hω (TriadicCube.subset_capped (TriadicCube.goodCubes ω) n hT)
  have hbound := A.measure_localGoodCentered_boundaryInterior_discrepancy_le hd μ
    (fun ω => TriadicCube.capped (TriadicCube.goodCubes ω) n) j hj C b c hb hc hcap
  refine (measure_mono ?_).trans hbound
  intro ω hω
  obtain ⟨x, hx, hne⟩ := hω
  have hQ := TriadicCube.cappedCube_spec (TriadicCube.goodCubes ω) n x
  have hR := TriadicCube.cappedCube_spec
    (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) A.vertices) n x
  rw [hcomm (TriadicCube.goodCubes ω)] at hR
  exact ⟨x, hx, _, _, hQ.1, hR.1, hQ.2, hR.2, hne⟩


/-- The global and local capped cells agree in the interior outside the union
of the global-capping and local-capping discrepancy events. -/
theorem measure_partitionCube_ne_localCappedPartitionCube_le (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ] (A : TriadicCube d)
    (n j : ℕ) (hj : 3 ≤ j) (C : ℝ≥0∞) (b c : ℝ) (hb : 1 < b) (hc : 0 < c)
    (hprob : ∀ T : TriadicCube d,
      μ {ω | T ∉ TriadicCube.goodCubes ω} ≤
        C * ENNReal.ofReal (Real.exp (-c * b ^ T.scale))) :
    μ {ω | PartitionEvent ω ∧ ∃ x ∈ A.boundaryInterior j,
      partitionCube ω x ≠ localCappedPartitionCube ω A.vertices n x} ≤
      (((2 * 3 ^ (A.scale - n) + 29) ^ d : ℕ) : ℝ≥0∞) * C *
        ENNReal.ofReal (Real.exp (-c * b ^ n)) *
        (∑' k : ℕ, ENNReal.ofReal (Real.exp (-c * (b - 1))) ^ k) +
      max 1 (C * ∑' k : ℕ, ENNReal.ofReal (Real.exp (-c * (b - 1))) ^ k) *
        ((2 * 3 ^ (A.scale - (j - 3 + 1)) + 29 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp ((-c * b ^ (j - 3 + 1)) / d)) := by
  classical
  let Eglobal : Set (Configuration d) := {ω | ∃ x ∈ A.vertices, ∃ Q : TriadicCube d,
    x ∈ Q.vertices ∧ Q.IsMaximalStopping (TriadicCube.goodCubes ω) ∧
      Q ≠ TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x}
  let Elocal : Set (Configuration d) := {ω | ∃ x ∈ A.boundaryInterior j,
    TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x ≠
      localCappedPartitionCube ω A.vertices n x}
  have hsub : {ω | PartitionEvent ω ∧ ∃ x ∈ A.boundaryInterior j,
      partitionCube ω x ≠ localCappedPartitionCube ω A.vertices n x} ⊆ Eglobal ∪ Elocal := by
    intro ω hω
    obtain ⟨hP, x, hx, hne⟩ := hω
    by_cases h : partitionCube ω x = TriadicCube.cappedCube (TriadicCube.goodCubes ω) n x
    · right
      exact ⟨x, hx, h ▸ hne⟩
    · left
      exact ⟨x, hx.1, partitionCube ω x, (partitionCube_spec hP x).1,
        (partitionCube_spec hP x).2, h⟩
  refine (measure_mono hsub).trans ((measure_union_le Eglobal Elocal).trans ?_)
  exact add_le_add
    (A.measure_ne_cappedCube_le_stretched μ (fun ω => TriadicCube.goodCubes ω) n C b c hb hc hprob)
    (measure_localCappedPartitionCube_ne_cappedCube_le hd μ A n j hj C b c hb hc hprob)


/-- The event that every local capped cell meeting `A` has scale less than `n`. -/
def localCappedStrictEvent (A : TriadicCube d) (n : ℕ) : Set (Configuration d) :=
  {ω | ∀ x ∈ A.vertices, (localCappedPartitionCube ω A.vertices n x).scale < n}

/-- The strict local cap event is measurable in the edges inside `A`. -/
theorem measurableSet_localCappedStrictEvent (A : TriadicCube d) (n : ℕ) :
    MeasurableSet[localEdgeSigma A.vertices] (localCappedStrictEvent A n) := by
  letI : MeasurableSpace (Configuration d) := localEdgeSigma A.vertices
  have hpoint (x : Vertex d) : MeasurableSet {ω : Configuration d |
      (localCappedPartitionCube ω A.vertices n x).scale < n} := by
    have heq : {ω : Configuration d | (localCappedPartitionCube ω A.vertices n x).scale < n} =
        ⋃ Q : TriadicCube d, {ω | localCappedPartitionCube ω A.vertices n x = Q ∧ Q.scale < n} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨_, rfl, h⟩
      · rintro ⟨Q, hQ, hscale⟩
        rwa [hQ]
    rw [heq]
    exact MeasurableSet.iUnion fun Q =>
      (measurableSet_localCappedPartitionCube_eq A.vertices n x Q).inter (MeasurableSet.const _)
  have heq : localCappedStrictEvent A n =
      ⋂ x ∈ A.toIntegerCube.vertices, {ω : Configuration d |
        (localCappedPartitionCube ω A.vertices n x).scale < n} := by
    ext ω
    simp only [localCappedStrictEvent, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h x hx
      exact h x ((A.mem_toIntegerCube_vertices x).1 hx)
    · intro h x hx
      exact h x ((A.mem_toIntegerCube_vertices x).2 hx)
  rw [heq]
  exact Finset.measurableSet_biInter _ (fun x _ => hpoint x)

/-- Strictly small global cells imply the strict local cap event on the partition event. -/
theorem mem_localCappedStrictEvent_of_partitionCube_scale_lt {ω : Configuration d}
    (hP : PartitionEvent ω) (A : TriadicCube d) (n : ℕ)
    (hsmall : ∀ x ∈ A.vertices, (partitionCube ω x).scale < n) :
    ω ∈ localCappedStrictEvent A n := by
  intro x hx
  let Q := partitionCube ω x
  let R := localCappedPartitionCube ω A.vertices n x
  have hxQ : x ∈ Q.vertices := (partitionCube_spec hP x).1
  have hQ : Q.IsMaximalStopping (TriadicCube.goodCubes ω) := (partitionCube_spec hP x).2
  have hxR : x ∈ R.vertices := mem_localCappedPartitionCube ω A.vertices n x
  have hR : R.IsMaximalStopping (TriadicCube.capped
      (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) A.vertices) n) :=
    (TriadicCube.cappedCube_spec _ n x).2
  have hGG : TriadicCube.goodCubes ω ⊆ TriadicCube.capped
      (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) A.vertices) n :=
    (TriadicCube.subset_localGoodCentered (TriadicCube.goodCubes ω) A.vertices).trans
      (TriadicCube.subset_capped _ n)
  have hsub : R.vertices ⊆ Q.vertices :=
    localCappedPartitionCube_vertices_subset_partitionCube hP A.vertices n x
  have hscale : R.scale ≤ Q.scale := by
    by_contra hnot
    have hlt : Q.scale < R.scale := Nat.lt_of_not_ge hnot
    have hcover : Q.vertices ⊆ R.vertices :=
      TriadicCube.vertices_subset_of_mem_of_scale_le hxQ hxR hlt.le
    have heq : R.vertices = Q.vertices := Set.Subset.antisymm hsub hcover
    rcases hR.1.2 with hz | ⟨digits, hbad⟩
    · omega
    have hbadG : R.child digits ∉ TriadicCube.stableGood (TriadicCube.goodCubes ω) :=
      fun h => hbad (TriadicCube.stableGood_mono hGG h)
    by_cases hstable : R ∈ TriadicCube.stableGood (TriadicCube.goodCubes ω)
    · have h := hQ.2 R ⟨hstable, Or.inr ⟨digits, hbadG⟩⟩ heq.symm.subset
      omega
    · apply hstable
      rw [TriadicCube.eq_ancestor_of_mem hxQ hxR hlt.le]
      exact TriadicCube.ancestor_mem_stableGood hQ.1.1 _
  exact hscale.trans_lt (hsmall x hx)


/-- At scales exceeding the cube's logarithmic volume, the global and local
capped partitions disagree in the trimmed cube with exponentially small probability. -/
theorem exists_measure_partitionCube_ne_localCappedPartitionCube_le_exp
    [NeZero d] (hd : 2 ≤ d) {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ ∀ (A : TriadicCube d) (n : ℕ),
      n < A.scale → K * A.scale ≤ (3 : ℝ) ^ n →
      latticeBondLaw d p {ω | PartitionEvent ω ∧ ∃ x ∈ A.boundaryInterior n,
        partitionCube ω x ≠ localCappedPartitionCube ω A.vertices n x} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ n)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hprob₀⟩ := exists_measure_not_mem_goodCubes_le hd hpc
  let S : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (Real.exp (-c₀ * ((3 : ℝ) - 1))) ^ k
  let D : ℝ≥0∞ := max 1 (ENNReal.ofReal C₀ * S)
  let W : ℝ := max 1 D.toReal
  let k : ℝ := c₀ / (9 * (d : ℝ))
  let K : ℝ := 28 + 2 * (d : ℝ) * Real.log 3 / k
  let C : ℝ := 2 * (31 : ℝ) ^ d * W
  let c : ℝ := k / 2
  have hd₀ : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hk : 0 < k := by dsimp [k]; positivity
  have hS : S ≠ ∞ := stretched_exp_geometric_sum_ne_top 3 c₀ (by norm_num) hc₀
  have hD : D ≠ ∞ := by
    dsimp only [D]
    apply ne_of_lt
    rw [max_lt_iff]
    exact ⟨by simp, lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)⟩
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDW : D ≤ ENNReal.ofReal W := by
    rw [← ENNReal.ofReal_toReal hD]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hKterm : 0 ≤ 2 * (d : ℝ) * Real.log 3 / k := by positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hK28 : 28 ≤ K := by dsimp [K]; linarith
  have hKlog : 2 * (d : ℝ) * Real.log 3 / k ≤ K := by dsimp [K]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hprob (T : TriadicCube d) :
      latticeBondLaw d p {ω | T ∉ TriadicCube.goodCubes ω} ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal (Real.exp (-c₀ * (3 : ℝ) ^ T.scale)) := by
    rw [← ENNReal.ofReal_mul hC₀]
    exact hprob₀ T
  refine ⟨K, C, c, hK, hC, hc, ?_⟩
  intro A n hnA hKm
  have hm : (1 : ℝ) ≤ A.scale := by exact_mod_cast (show 1 ≤ A.scale by omega)
  have hKle : K ≤ K * (A.scale : ℝ) := by
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hm)]
  have hn : 3 ≤ n := by
    by_contra h
    have hn2 : n ≤ 2 := by omega
    have hp : (3 : ℝ) ^ n ≤ 9 := by
      calc (3 : ℝ) ^ n ≤ (3 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hn2
        _ = 9 := by norm_num
    linarith
  have hbudget : (d : ℝ) * (A.scale : ℝ) * Real.log 3 ≤ k / 2 * (3 : ℝ) ^ n := by
    have h := mul_le_mul_of_nonneg_right hKlog (Nat.cast_nonneg A.scale)
    have h' := mul_le_mul_of_nonneg_left (h.trans hKm) hk.le
    have he : k * (2 * (d : ℝ) * Real.log 3 / k * (A.scale : ℝ)) =
        2 * (d : ℝ) * (A.scale : ℝ) * Real.log 3 := by field_simp [hk.ne']
    rw [he] at h'
    nlinarith only [h']
  let N : ℕ := 31 ^ d * 3 ^ (d * A.scale)
  let Z : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-k * (3 : ℝ) ^ n))
  have hbase (t : ℕ) : 2 * 3 ^ (A.scale - t) + 29 ≤ 31 * 3 ^ A.scale := by
    have hp : 3 ^ (A.scale - t) ≤ 3 ^ A.scale := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have ho : 1 ≤ 3 ^ A.scale := Nat.one_le_pow _ _ (by omega)
    omega
  have hNpow : (31 * 3 ^ A.scale) ^ d = N := by
    dsimp only [N]
    rw [mul_pow, ← pow_mul, Nat.mul_comm A.scale d]
  have hcountG : (((2 * 3 ^ (A.scale - n) + 29) ^ d : ℕ) : ℝ≥0∞) ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_left (hbase n) d).trans_eq hNpow
  have hcountL : ((2 * 3 ^ (A.scale - (n - 3 + 1)) + 29 : ℕ) : ℝ≥0∞) ≤ N := by
    exact_mod_cast (hbase (n - 3 + 1)).trans ((Nat.le_self_pow (by omega) _).trans_eq hNpow)
  have hkC : k ≤ c₀ := by
    dsimp only [k]
    apply (div_le_iff₀ (show (0 : ℝ) < 9 * (d : ℝ) by positivity)).2
    have hdR1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith [mul_nonneg hc₀.le (sub_nonneg.mpr hdR1)]
  have hglobal : ENNReal.ofReal (Real.exp (-c₀ * (3 : ℝ) ^ n)) ≤ Z := by
    dsimp only [Z]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hkC) (show (0 : ℝ) ≤ 3 ^ n by positivity)]
  have hpows : (3 : ℝ) ^ n = 9 * (3 : ℝ) ^ (n - 3 + 1) := by
    calc (3 : ℝ) ^ n = (3 : ℝ) ^ ((n - 3 + 1) + 2) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num; ring
  have hlocal : ENNReal.ofReal (Real.exp ((-c₀ * (3 : ℝ) ^ (n - 3 + 1)) / d)) = Z := by
    dsimp only [Z]
    congr 2
    rw [hpows]
    dsimp only [k]
    field_simp [hdR.ne']
  have hraw := measure_partitionCube_ne_localCappedPartitionCube_le hd₀ (latticeBondLaw d p)
    A n n hn (ENNReal.ofReal C₀) 3 c₀ (by norm_num) hc₀ hprob
  have hbound : latticeBondLaw d p {ω | PartitionEvent ω ∧ ∃ x ∈ A.boundaryInterior n,
      partitionCube ω x ≠ localCappedPartitionCube ω A.vertices n x} ≤
      2 * (N : ℝ≥0∞) * D * Z := by
    refine hraw.trans ?_
    change (((2 * 3 ^ (A.scale - n) + 29) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal C₀ *
      ENNReal.ofReal (Real.exp (-c₀ * (3 : ℝ) ^ n)) * S +
      D * ((2 * 3 ^ (A.scale - (n - 3 + 1)) + 29 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp ((-c₀ * (3 : ℝ) ^ (n - 3 + 1)) / d)) ≤ _
    have hg : (((2 * 3 ^ (A.scale - n) + 29) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal C₀ *
        ENNReal.ofReal (Real.exp (-c₀ * (3 : ℝ) ^ n)) * S ≤ (N : ℝ≥0∞) * D * Z := by
      calc _ = (((2 * 3 ^ (A.scale - n) + 29) ^ d : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal C₀ * S) * ENNReal.ofReal (Real.exp (-c₀ * (3 : ℝ) ^ n)) := by ac_rfl
        _ ≤ _ := mul_le_mul' (mul_le_mul' hcountG (le_max_right _ _)) hglobal
    have hl : D * ((2 * 3 ^ (A.scale - (n - 3 + 1)) + 29 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp ((-c₀ * (3 : ℝ) ^ (n - 3 + 1)) / d)) ≤ (N : ℝ≥0∞) * D * Z := by
      rw [hlocal]
      calc _ ≤ D * N * Z := mul_le_mul' (mul_le_mul' le_rfl hcountL) le_rfl
        _ = _ := by ac_rfl
    calc _ ≤ (N : ℝ≥0∞) * D * Z + (N : ℝ≥0∞) * D * Z := add_le_add hg hl
      _ = _ := by ring
  have hvol : ((3 : ℝ) ^ A.scale) ^ d = Real.exp ((d : ℝ) * (A.scale : ℝ) * Real.log 3) := by
    rw [show (d : ℝ) * (A.scale : ℝ) * Real.log 3 =
      (d : ℝ) * ((A.scale : ℝ) * Real.log 3) by ring,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hN : (N : ℝ≥0∞) = ENNReal.ofReal ((31 : ℝ) ^ d *
      Real.exp ((d : ℝ) * (A.scale : ℝ) * Real.log 3)) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    dsimp only [N]
    push_cast
    rw [Nat.mul_comm d A.scale, pow_mul, hvol]
  have hreal : (d : ℝ) * (A.scale : ℝ) * Real.log 3 + -k * (3 : ℝ) ^ n ≤
      -c * (3 : ℝ) ^ n := by
    dsimp only [c]
    nlinarith only [hbudget]
  refine hbound.trans ?_
  rw [hN]
  calc 2 * ENNReal.ofReal ((31 : ℝ) ^ d *
        Real.exp ((d : ℝ) * (A.scale : ℝ) * Real.log 3)) * D * Z
      ≤ 2 * ENNReal.ofReal ((31 : ℝ) ^ d *
        Real.exp ((d : ℝ) * (A.scale : ℝ) * Real.log 3)) * ENNReal.ofReal W * Z := by gcongr
    _ = ENNReal.ofReal (C * Real.exp ((d : ℝ) * (A.scale : ℝ) * Real.log 3 +
          -k * (3 : ℝ) ^ n)) := by
      dsimp only [C, Z]
      rw [Real.exp_add, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_ofNat]
      ac_rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hreal) hC.le)

end Rigidity.Percolation
