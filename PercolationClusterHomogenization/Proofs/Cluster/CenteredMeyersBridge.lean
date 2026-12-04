import PercolationClusterHomogenization.Proofs.Cluster.CenteredTripleGood
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMeyersPartition

/-!
# Meyers estimates on a centered component

A component of the centered triple is closed under open edges inside that triple.
The Meyers estimate restricts to any subset of the base cube while retaining the
base-cube normalization and the energy of the full component.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical

variable {d : ℕ}

/-- The open component of `r` inside the centered triple, as a finite set. -/
noncomputable def centeredTripleComponent (ω : Configuration d) (k : ℕ) (y r : Vertex d) :
    Finset (Vertex d) :=
  (enlSquare k y).vertices.filter fun z =>
    (openIn ω (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable r z

theorem mem_centeredTripleComponent {ω : Configuration d} {k : ℕ} {y r z : Vertex d} :
    z ∈ centeredTripleComponent ω k y r ↔
      z ∈ enl 1 k y ∧
        (openIn ω (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable r z := by
  simp only [centeredTripleComponent, Finset.mem_filter, mem_enlSquare_vertices]

theorem centeredTripleComponent_subset (ω : Configuration d) (k : ℕ) (y r : Vertex d) :
    centeredTripleComponent ω k y r ⊆ enl 1 k y :=
  fun _ hz => (mem_centeredTripleComponent.mp hz).1

theorem centeredTripleComponent_closed (ω : Configuration d) (k : ℕ) (y r : Vertex d) :
    ∀ z ∈ centeredTripleComponent ω k y r, ∀ w, (openGraph ω).Adj z w →
      w ∈ enl 1 k y → w ∈ centeredTripleComponent ω k y r := by
  intro z hz w hzw hw
  obtain ⟨hzbox, hreach⟩ := mem_centeredTripleComponent.mp hz
  refine mem_centeredTripleComponent.mpr ⟨hw, hreach.trans ?_⟩
  exact SimpleGraph.Adj.reachable ⟨hzw, mem_enlSquare_vertices.mpr hzbox,
    mem_enlSquare_vertices.mpr hw⟩

/-- The translated crossing cluster of a well-connected origin triple is its centered component. -/
theorem mem_centeredTripleComponent_iff_crossingCluster (hd : 0 < d)
    {ω : Configuration d} {k : ℕ} (hk : 1 ≤ k) (y r z : Vertex d)
    (hroot : (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω) r) :
    z ∈ centeredTripleComponent ω k y (r + center k y) ↔
      z - center k y ∈ (⟨k + 1, 0⟩ : TriadicCube d).crossingCluster
        (configurationTranslation (-center k y) ω) := by
  let Q : TriadicCube d := ⟨k + 1, 0⟩
  let c := center k y
  let ω₀ := configurationTranslation (-c) ω
  have ht : IsTranslate c Q.vertices (↑(enlSquare k y).vertices : Set (Vertex d)) := by
    rw [enlSquare_eq_origin_shift]
    intro v
    rw [← TriadicCube.mem_toIntegerCube_vertices]
    exact Q.toIntegerCube.isTranslate_shift_vertices c v
  have htrans := openIn_reachable_translation_sub_iff c ω₀ ht (r + c) z
  have hcfg : configurationTranslation c ω₀ = ω := by
    simp only [ω₀, configurationTranslation_add, add_neg_cancel, configurationTranslation_zero]
  rw [hcfg, add_sub_cancel_right] at htrans
  rw [hroot.crossingCluster_eq hd (by change 2 ≤ k + 1; omega)]
  constructor
  · intro hz
    exact htrans.mp (mem_centeredTripleComponent.mp hz).2
  · intro hz
    have hzr : (openIn ω (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable (r + c) z :=
      htrans.mpr hz
    have hrbox : r + c ∈ (↑(enlSquare k y).vertices : Set (Vertex d)) :=
      (ht r).2 hroot.1.1
    exact mem_centeredTripleComponent.mpr
      ⟨mem_enlSquare_vertices.mp (mem_of_reachable_openIn_of_mem hrbox hzr), hzr⟩

/-- Centered triple goodness provides a root in the translated configuration. -/
theorem CenteredTripleGood.exists_root {ω : Configuration d} {k : ℕ} {y : Vertex d}
    (hgood : centeredTripleGood ω k y) :
    ∃ r, (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω) r :=
  ((⟨k + 1, 0⟩ : TriadicCube d).wellConnectedIn_threeQuarter_iff _).1
    ((centeredTripleGood_iff ω k y).1 hgood).1

/-- The central child of the translated triple is the base triadic cube. -/
theorem origin_center_child_shift (k : ℕ) (y : Vertex d) :
    (((⟨k + 1, 0⟩ : TriadicCube d).child (fun _ => 1)).shift (center k y)) =
      ⟨k, idx k y⟩ := by
  apply TriadicCube.ext
  · simp only [TriadicCube.shift, TriadicCube.child, Nat.add_sub_cancel]
  · funext i
    simp only [TriadicCube.shift, TriadicCube.child, Nat.add_sub_cancel, Pi.zero_apply,
      mul_zero, Fin.val_one, Nat.cast_one, zero_add, sub_self, zero_add,
      TriadicCube.side, center]
    exact Int.mul_ediv_cancel_left _ (by positivity)

/-- The base crossing cluster lies in the centered triple component. -/
theorem crossingClusterVertices_subset_centeredTripleComponent (hd : 0 < d)
    {ω : Configuration d} {k : ℕ} (hk : 1 ≤ k) (y r : Vertex d)
    (hroot : (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω) r) :
    crossingClusterVertices ω ⟨k, idx k y⟩ ⊆
      centeredTripleComponent ω k y (r + center k y) := by
  intro z hz
  apply (mem_centeredTripleComponent_iff_crossingCluster hd hk y r z hroot).2
  let Q : TriadicCube d := ⟨k + 1, 0⟩
  let c := center k y
  let ω₀ := configurationTranslation (-c) ω
  have hc : ∀ i, (Q.child (fun _ => 1)).side ∣ c i := by
    intro i
    change (3 : ℤ) ^ (k + 1 - 1) ∣ (3 : ℤ) ^ k * idx k y i
    simpa only [Nat.add_sub_cancel] using dvd_mul_right ((3 : ℤ) ^ k) (idx k y i)
  have hchild := TriadicCube.add_mem_crossingCluster_shift_iff hc ω₀ (z - c)
  have hcfg : configurationTranslation c ω₀ = ω := by
    simp only [ω₀, configurationTranslation_add, add_neg_cancel, configurationTranslation_zero]
  rw [hcfg, sub_add_cancel, origin_center_child_shift] at hchild
  exact hroot.crossingCluster_child_subset_crossingCluster hd (by change 2 ≤ k + 1; omega)
    (fun _ => 1) (hchild.mp (mem_crossingClusterVertices.mp hz))

/-- Restrict the numerator to a subset of the base cube without changing its normalization. -/
theorem meyersCube_sum_subset (ω : Configuration d) {ε C : ℝ} {k : ℕ} {y : Vertex d}
    (hM : GeneralDim.MeyersCube ε C ω k y) (U B : Finset (Vertex d))
    (hU : U ⊆ enl 1 k y)
    (hclosed : ∀ z ∈ U, ∀ w, (openGraph ω).Adj z w → w ∈ enl 1 k y → w ∈ U)
    (hB : B ⊆ cube k y) (u : Vertex d → ℝ)
    (hu : ∀ z ∈ U, (∀ w, (openGraph ω).Adj z w → w ∈ U) →
      openLaplacian ω u z = 0) :
    (∑ z ∈ B, clusterEnergy ω U u z ^ (1 + ε / 2)) / (cube k y).card ≤
      C * ((∑ z ∈ U, clusterEnergy ω U u z) / (enl 1 k y).card) ^ (1 + ε / 2) := by
  have hsum : (∑ z ∈ B, clusterEnergy ω U u z ^ (1 + ε / 2)) ≤
      ∑ z ∈ cube k y, clusterEnergy ω U u z ^ (1 + ε / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hB fun z _ _ =>
      Real.rpow_nonneg (clusterEnergy_nonneg ω U u z) _
  have heq : (∑ z ∈ enl 1 k y, clusterEnergy ω U u z) =
      ∑ z ∈ U, clusterEnergy ω U u z := by
    symm
    apply Finset.sum_subset hU
    intro z _ hz
    simp only [clusterEnergy, if_neg hz]
  have h := hM U hU hclosed u hu
  unfold avg at h
  rw [heq] at h
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans h

/-- The component form of the restricted Meyers estimate. -/
theorem meyersCube_centeredTripleComponent (ω : Configuration d) {ε C : ℝ} {k : ℕ}
    {y r : Vertex d} (hM : GeneralDim.MeyersCube ε C ω k y)
    (B : Finset (Vertex d)) (hB : B ⊆ cube k y) (u : Vertex d → ℝ)
    (hu : ∀ z ∈ centeredTripleComponent ω k y r,
      (∀ w, (openGraph ω).Adj z w → w ∈ centeredTripleComponent ω k y r) →
        openLaplacian ω u z = 0) :
    (∑ z ∈ B, clusterEnergy ω (centeredTripleComponent ω k y r) u z ^ (1 + ε / 2)) /
        (cube k y).card ≤
      C * ((∑ z ∈ centeredTripleComponent ω k y r,
        clusterEnergy ω (centeredTripleComponent ω k y r) u z) / (enl 1 k y).card) ^
          (1 + ε / 2) :=
  meyersCube_sum_subset ω hM _ B (centeredTripleComponent_subset ω k y r)
    (centeredTripleComponent_closed ω k y r) hB u hu

/-- Zero total component energy forces the restricted higher-energy numerator to vanish. -/
theorem sum_clusterEnergy_rpow_eq_zero_of_sum_eq_zero (ω : Configuration d)
    (U B : Finset (Vertex d)) (u : Vertex d → ℝ) {p : ℝ} (hp : p ≠ 0)
    (hzero : (∑ z ∈ U, clusterEnergy ω U u z) = 0) :
    (∑ z ∈ B, clusterEnergy ω U u z ^ p) = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  have hz : clusterEnergy ω U u z = 0 := by
    by_cases hzU : z ∈ U
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => clusterEnergy_nonneg ω U u z)).1
        hzero z hzU
    · simp only [clusterEnergy, if_neg hzU]
  rw [hz, Real.zero_rpow hp]

/-- If the normalized component energy is zero, the restricted numerator vanishes. -/
theorem sum_clusterEnergy_rpow_eq_zero_of_average_eq_zero (ω : Configuration d)
    (U B : Finset (Vertex d)) (u : Vertex d → ℝ) (k : ℕ) (y : Vertex d)
    {p : ℝ} (hp : p ≠ 0)
    (hzero : (∑ z ∈ U, clusterEnergy ω U u z) / (enl 1 k y).card = 0) :
    (∑ z ∈ B, clusterEnergy ω U u z ^ p) = 0 := by
  have hcard : ((enl 1 k y).card : ℝ) ≠ 0 := by
    rw [card_enl]
    positivity
  exact sum_clusterEnergy_rpow_eq_zero_of_sum_eq_zero ω U B u hp
    ((div_eq_zero_iff.mp hzero).resolve_right hcard)

/-- The base crossing cluster estimate with the centered component as its denominator domain. -/
theorem meyersCube_base_crossingCluster (ω : Configuration d) {ε C : ℝ}
    {k : ℕ} (y r : Vertex d)
    (hM : GeneralDim.MeyersCube ε C ω k y) (u : Vertex d → ℝ)
    (hu : ∀ z ∈ centeredTripleComponent ω k y (r + center k y),
      (∀ w, (openGraph ω).Adj z w →
        w ∈ centeredTripleComponent ω k y (r + center k y)) →
          openLaplacian ω u z = 0) :
    (∑ z ∈ crossingClusterVertices ω ⟨k, idx k y⟩,
      clusterEnergy ω (centeredTripleComponent ω k y (r + center k y)) u z ^ (1 + ε / 2)) /
        (cube k y).card ≤
      C * ((∑ z ∈ centeredTripleComponent ω k y (r + center k y),
        clusterEnergy ω (centeredTripleComponent ω k y (r + center k y)) u z) /
          (enl 1 k y).card) ^ (1 + ε / 2) := by
  apply meyersCube_centeredTripleComponent ω hM _ ?_ u hu
  intro z hz
  exact mem_triadicCube_idx_iff.mp
    ((⟨k, idx k y⟩ : TriadicCube d).crossingCluster_subset ω
      (mem_crossingClusterVertices.mp hz))

/-- A power estimate with constant `K^(2+ε)` implies the corresponding root estimate. -/
theorem meyers_root_le_of_power_le {A B K ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hε : 0 < ε)
    (h : A ≤ K ^ (2 + ε) * B ^ (1 + ε / 2)) :
    A ^ (1 / (2 + ε)) ≤ K * B ^ (1 / 2 : ℝ) := by
  have hq : (0 : ℝ) < 2 + ε := by linarith
  have hpow := Real.rpow_le_rpow hA h (show (0 : ℝ) ≤ 1 / (2 + ε) by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hK _) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hK, ← Real.rpow_mul hB] at hpow
  have h1 : (2 + ε) * (1 / (2 + ε)) = 1 := by field_simp
  have h2 : (1 + ε / 2) * (1 / (2 + ε)) = (1 / 2 : ℝ) := by field_simp
  rwa [h1, h2, Real.rpow_one] at hpow

/-- The root and power forms use constants related by the exponent `2+ε`. -/
theorem meyers_root_le_iff_power_le {A B K ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    A ^ (1 / (2 + ε)) ≤ K * B ^ (1 / 2 : ℝ) ↔
      A ≤ K ^ (2 + ε) * B ^ (1 + ε / 2) := by
  constructor
  · intro h
    have hq : (0 : ℝ) < 2 + ε := by linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h hq.le
    rw [Real.mul_rpow hK (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB] at hpow
    have h1 : (1 / (2 + ε)) * (2 + ε) = 1 := by field_simp
    have h2 : (1 / 2 : ℝ) * (2 + ε) = 1 + ε / 2 := by ring
    rwa [h1, h2, Real.rpow_one] at hpow
  · exact meyers_root_le_of_power_le hA hB hK hε

end Rigidity.Proofs.Cluster
