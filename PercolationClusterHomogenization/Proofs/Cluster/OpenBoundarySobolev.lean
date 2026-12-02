import PercolationClusterHomogenization.Proofs.Cluster.OpenBoundaryCoarseData
import PercolationClusterHomogenization.Proofs.Cluster.SobolevCoarseZero

/-!
# Weighted cluster Sobolev inequality with zero open-boundary trace
-/

namespace Rigidity.Percolation

open Finset LatticeProb.Percolation

variable {d : ℕ}

/-- Armstrong–Dario, Proposition 3.4, for functions vanishing at the crossing-cluster
vertices with an open edge leaving the cube. The weight uses the partition reach scale. -/
theorem exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary (hd : 2 ≤ d) {s t : ℝ}
    (hs : (d : ℝ) / (d - 1) ≤ s) (ht : t = s * d / (s + d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (U : TriadicCube d)
      (hU : PartitionResolved ω U) (w : Vertex d → ℝ),
      (∀ x ∈ crossingClusterVertices ω U, ∀ y ∉ U.vertices,
        (openGraph ω).Adj x y → w x = 0) →
        ∑ x ∈ crossingClusterVertices ω U, |w x| ^ s ≤
          K * (∑ z ∈ crossingClusterVertices ω U,
            ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hU).reachScale z) ^ (t * d) *
              gradNormIn (openGraph ω) (crossingClusterVertices ω U) w z ^ t) ^ (s / t) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hdm : (0 : ℝ) < d - 1 := by linarith
  have hsd : (d : ℝ) ≤ s * (d - 1) := by rwa [div_le_iff₀ hdm] at hs
  have hs0 : 0 < s := by nlinarith
  have hs1 : 1 ≤ s := by nlinarith
  have hsd0 : 0 < s + d := by linarith
  have ht1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ hsd0]
    nlinarith
  have hts : t ≤ s := by
    rw [ht, div_le_iff₀ hsd0]
    nlinarith
  obtain ⟨S, hS, hLS⟩ := exists_latticeSobolevZeroOn hd hs ht
  set C₂ : ℝ := 3 / 2 * (2 * ((3 : ℕ) : ℝ) + 2) ^ d * (2 * ((3 : ℕ) : ℝ) + 1) ^ d *
    (2 * √(d : ℝ)) with hC₂
  set C₃ : ℝ := 2 * (d : ℝ) * ((21 ^ d : ℕ) : ℝ) * ((1 + 3 ^ d : ℕ) : ℝ) * 3 ^ (1 * d) *
    (2 * √(d : ℝ)) with hC₃
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  refine ⟨2 ^ (s - 1) * (C₂ ^ s + S * (C₃ ^ t) ^ (s / t)) * 2 ^ (s / t), by positivity, ?_⟩
  intro ω hP U hU w hw
  let P := openBoundaryPartitionCoarseData hd0 hP U hU
  have hPair : P.PairOverlap (1 + 3 ^ d) (21 ^ d) 1 :=
    P.pairOverlap_of_mem
      (fun _ _ _ hz => (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2)
      (fun _ _ _ _ hn => by
        obtain ⟨a, ha, b, hb, hab⟩ := hn
        have h := partitionCube_scales_close hP hab
        rw [partitionCube_eq_of_mem hP ha, partitionCube_eq_of_mem hP hb] at h
        exact h.1)
  have h32 := P.sum_abs_sub_coarsen_rpow_le_reach (c := 3)
    (fun x _ => Finset.inter_subset_left.trans (partitionRegion_subset_thicken hP U x))
    hd0 w hs1
  have h33 := P.sum_gradNormIn_coarsen_rpow_le hPair
    (Nat.le_add_right 1 _) (Nat.one_le_pow _ _ (by norm_num)) hd0 w ht1
  exact P.sum_rpow_le_of_latticeSobolevZeroOn_reach hs1 ht1 hts
    (Real.rpow_nonneg hC₂0 s) (Real.rpow_nonneg hC₃0 t) hS (hLS _) w h32 h33
    (openBoundaryPartitionCoarseData_zero_trace hd0 hP hU w hw)

/-- The reach-weighted Sobolev inequality when the original coarsening vanishes on the open
boundary. Each partition cell meeting the lattice boundary also meets the open boundary. -/
theorem exists_partition_sum_rpow_le_of_coarsen_eq_zero_on_open_boundary (hd : 2 ≤ d) {s t : ℝ}
    (hs : (d : ℝ) / (d - 1) ≤ s) (ht : t = s * d / (s + d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (U : TriadicCube d)
      (hU : PartitionResolved ω U) (w : Vertex d → ℝ),
      (∀ x ∈ crossingClusterVertices ω U, ∀ y ∉ U.vertices,
        (openGraph ω).Adj x y → w (partitionAnchor ω x) = 0) →
        ∑ x ∈ crossingClusterVertices ω U, |w x| ^ s ≤
          K * (∑ z ∈ crossingClusterVertices ω U,
            ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hU).reachScale z) ^ (t * d) *
              gradNormIn (openGraph ω) (crossingClusterVertices ω U) w z ^ t) ^ (s / t) := by
  obtain ⟨K, hK, hSobolev⟩ := exists_partition_sum_rpow_le_of_coarsen_eq_zero hd hs ht
  refine ⟨K, hK, fun ω hP U hU w hw => hSobolev ω hP U hU w ?_⟩
  intro x hx y hxy hy
  obtain ⟨a, ha, haU, _, b, _, hb, hab⟩ := exists_crossingCluster_anchor_adj_of_boundary
    (by omega) hP hU ((U.mem_toIntegerCube_vertices x).1 hx)
    (fun hyU => hy ((U.mem_toIntegerCube_vertices y).2 hyU)) hxy
  rw [← partitionAnchor_eq_of_mem hP ((partitionCube ω x).crossingCluster_subset ω ha)]
  exact hw a (mem_crossingClusterVertices.2 haU) b hb hab

/-- Armstrong–Dario, Proposition 3.4 with `w = 0` on the open
boundary, using the paper's power of the size of each partition cell. -/
theorem exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary_cell_size
    (hd : 2 ≤ d) {s t : ℝ} (hs : (d : ℝ) / (d - 1) ≤ s)
    (ht : t = s * d / (s + d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (_hP : PartitionEvent ω) (U : TriadicCube d)
      (_hU : PartitionResolved ω U) (w : Vertex d → ℝ),
      (∀ x ∈ crossingClusterVertices ω U, ∀ y ∉ U.vertices,
        (openGraph ω).Adj x y → w x = 0) →
        ∑ x ∈ crossingClusterVertices ω U, |w x| ^ s ≤
          K * (∑ z ∈ crossingClusterVertices ω U,
            ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (s * d) *
              gradNormIn (openGraph ω) (crossingClusterVertices ω U) w z ^ t) ^ (s / t) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hdm : (0 : ℝ) < d - 1 := by linarith
  have hsd : (d : ℝ) ≤ s * (d - 1) := by rwa [div_le_iff₀ hdm] at hs
  have hs0 : 0 < s := by nlinarith
  have hs1 : 1 ≤ s := by nlinarith
  have hsd0 : 0 < s + d := by linarith
  have ht1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ hsd0]
    nlinarith
  have hts : t ≤ s := by
    rw [ht, div_le_iff₀ hsd0]
    nlinarith
  obtain ⟨S, hS, hLS⟩ := exists_latticeSobolevZeroOn hd hs ht
  let C₂ : ℝ := ((21 ^ d : ℕ) : ℝ) * ((7 ^ d : ℕ) : ℝ) * 3 ^ (1 * d) * (2 * √(d : ℝ))
  let C₃ : ℝ := 2 * (d : ℝ) * ((21 ^ d : ℕ) : ℝ) * ((1 + 3 ^ d : ℕ) : ℝ) * 3 ^ (1 * d) *
    (2 * √(d : ℝ))
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  let K₀ := 2 ^ (s - 1) * (C₂ ^ s + S * ((C₃ ^ t) ^ (s / t)))
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  refine ⟨K₀ * 2 ^ (s / t), by positivity, ?_⟩
  intro ω hP U hU w hw
  let P := openBoundaryLocalPartitionCoarseData hd0 hP U hU
  have hPair : P.PairOverlap (1 + 3 ^ d) (21 ^ d) 1 :=
    P.pairOverlap_of_mem
      (fun _ _ _ hz => (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2)
      (fun _ _ _ _ hn => by
        obtain ⟨a, ha, b, hb, hab⟩ := hn
        have h := partitionCube_scales_close hP hab
        rw [partitionCube_eq_of_mem hP ha, partitionCube_eq_of_mem hP hb] at h
        exact h.1)
  have hRegion : P.RegionOverlap (7 ^ d) (21 ^ d) 1 :=
    openBoundaryLocalPartitionCoarseData_regionOverlap hd0 hP U hU
  let L (z : Vertex d) := (3 : ℝ) ^ (partitionCube ω z).scale
  let a (z : Vertex d) := L z ^ (s * d)
  let b (z : Vertex d) := L z ^ (t * d - 1)
  let g := gradNormIn (openGraph ω) P.cluster w
  have hL (z : Vertex d) : 1 ≤ L z := one_le_pow₀ (by norm_num)
  have ha (z : Vertex d) : 0 ≤ a z := Real.rpow_nonneg (zero_le_one.trans (hL z)) _
  have hb (z : Vertex d) : 0 ≤ b z := Real.rpow_nonneg (zero_le_one.trans (hL z)) _
  have h32 := P.sum_abs_sub_coarsen_rpow_le hRegion (Nat.one_le_pow _ _ (by norm_num))
    (Nat.one_le_pow _ _ (by norm_num)) w hs1
  have h33 := P.sum_gradNormIn_coarsen_rpow_le hPair
    (Nat.le_add_right 1 _) (Nat.one_le_pow _ _ (by norm_num)) hd0 w ht1
  have hSob := P.sum_rpow_le_of_latticeSobolevZeroOn hs1 ht1 hts
    (Real.rpow_nonneg hC₂ s) (Real.rpow_nonneg hC₃ t) hS ha hb (hLS _) w h32 h33
    (openBoundaryPartitionCoarseData_zero_trace hd0 hP hU w hw)
  let M := ∑ z ∈ P.cluster, a z * g z ^ t
  let W := ∑ z ∈ P.cluster, (a z ^ (t / s) + b z) * g z ^ t
  have hW : 0 ≤ W := Finset.sum_nonneg fun z _ => by
    exact mul_nonneg (add_nonneg (Real.rpow_nonneg (ha z) _) (hb z))
      (Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _)
  have hM : 0 ≤ M := Finset.sum_nonneg fun z _ =>
    mul_nonneg (ha z) (Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _)
  have hbound : W ≤ 2 * M := by
    dsimp only [W, M]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hpower : s * (d : ℝ) * (t / s) = t * d := by field_simp
    have htd : t * (d : ℝ) ≤ s * d := mul_le_mul_of_nonneg_right hts (by positivity)
    have h₁ : a z ^ (t / s) ≤ a z := by
      dsimp only [a]
      rw [← Real.rpow_mul (zero_le_one.trans (hL z)), hpower]
      exact Real.rpow_le_rpow_of_exponent_le (hL z) htd
    have h₂ : b z ≤ a z := Real.rpow_le_rpow_of_exponent_le (hL z) (by linarith)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((add_le_add h₁ h₂).trans_eq (by ring))
      (Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _)
  change ∑ x ∈ P.cluster, |w x| ^ s ≤ K₀ * 2 ^ (s / t) * M ^ (s / t)
  calc
    _ ≤ K₀ * W ^ (s / t) := hSob
    _ ≤ K₀ * (2 * M) ^ (s / t) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hW hbound (by positivity)) hK₀
    _ = _ := by rw [Real.mul_rpow (by norm_num) hM]; ring

end Rigidity.Percolation
