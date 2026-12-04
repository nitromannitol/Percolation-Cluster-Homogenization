import PercolationClusterHomogenization.Proofs.Cluster.CenteredMeyersBridge
import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterVariations
import PercolationClusterHomogenization.Proofs.Cluster.ReverseHolderSobolev

/-!
# Finite-cluster harmonicity and energy

The unit-bond Laplacian and gradient magnitude of a function on a finite set
are related to the lattice representatives used in the Meyers estimate.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical

variable {d : ℕ}

/-- The vertices whose open neighbors all belong to the finite set. -/
def openInterior (ω : Configuration d) (U : Finset (Vertex d)) : Set (Vertex d) :=
  {x | x ∈ U ∧ ∀ y, (openGraph ω).Adj x y → y ∈ U}

/-- The finite-cluster Laplacian uses the opposite sign to the elliptic operator. -/
theorem finiteClusterLaplacianAt_apply (ω : Configuration d) (U : Finset (Vertex d))
    (u : FiniteClusterFun U) (x : ↥U) :
    finiteClusterLaplacianAt ω U x u =
      ∑ y : ↥U, if (openGraph ω).Adj x.1 y.1 then u y - u x else 0 := by
  simp only [finiteClusterLaplacianAt, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> rfl

/-- The source elliptic operator is the negative of the finite-cluster Laplacian. -/
theorem neg_finiteClusterLaplacianAt_apply (ω : Configuration d) (U : Finset (Vertex d))
    (u : FiniteClusterFun U) (x : ↥U) :
    -finiteClusterLaplacianAt ω U x u =
      ∑ y : ↥U, if (openGraph ω).Adj x.1 y.1 then u x - u y else 0 := by
  rw [finiteClusterLaplacianAt_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp only [neg_sub, neg_zero]

/-- At an open-interior vertex the finite Laplacian equals the full open Laplacian. -/
theorem finiteClusterLaplacianAt_eq_openLaplacian (ω : Configuration d)
    (U : Finset (Vertex d)) (u : FiniteClusterFun U) (v : Vertex d → ℝ)
    (hv : ∀ (x : Vertex d) (hx : x ∈ U), v x = u ⟨x, hx⟩) (x : ↥U)
    (hint : ∀ y, (openGraph ω).Adj x.1 y → y ∈ U) :
    finiteClusterLaplacianAt ω U x u = openLaplacian ω v x.1 := by
  rw [finiteClusterLaplacianAt_apply, openLaplacian]
  have hset : (openGraph ω).neighborFinset x.1 = U.filter (fun y => (openGraph ω).Adj x.1 y) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨hint y h, h⟩, fun h => h.2⟩
  rw [hset, Finset.sum_filter, ← Finset.sum_coe_sort U]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs with h
  · rw [hv y.1 y.2, hv x.1 x.2]
  · rfl

/-- Harmonicity on the open interior is independent of the extension. -/
theorem finiteClusterHarmonicOn_openInterior_iff (ω : Configuration d)
    (U : Finset (Vertex d)) (u : FiniteClusterFun U) (v : Vertex d → ℝ)
    (hv : ∀ (x : Vertex d) (hx : x ∈ U), v x = u ⟨x, hx⟩) :
    u ∈ finiteClusterHarmonicOn ω U (openInterior ω U) ↔
      ∀ x ∈ U, (∀ y, (openGraph ω).Adj x y → y ∈ U) → openLaplacian ω v x = 0 := by
  rw [mem_finiteClusterHarmonicOn]
  constructor
  · intro h x hx hi
    rw [← finiteClusterLaplacianAt_eq_openLaplacian ω U u v hv ⟨x, hx⟩ hi]
    exact h ⟨x, hx⟩ ⟨hx, hi⟩
  · intro h x hx
    rw [finiteClusterLaplacianAt_eq_openLaplacian ω U u v hv x hx.2]
    exact h x.1 x.2 hx.2

/-- The squared gradient is independent of values outside the finite set. -/
theorem clusterGradSq_congr_on (ω : Configuration d) (U : Finset (Vertex d))
    (v w : Vertex d → ℝ) (h : ∀ x ∈ U, v x = w x) {x : Vertex d} (hx : x ∈ U) :
    clusterGradSq ω U v x = clusterGradSq ω U w x := by
  unfold clusterGradSq
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [h x hx, h y (Finset.mem_filter.mp hy).2]

/-- The zero-extended cluster energy is independent of values outside the finite set. -/
theorem clusterEnergy_congr_on (ω : Configuration d) (U : Finset (Vertex d))
    (v w : Vertex d → ℝ) (h : ∀ x ∈ U, v x = w x) (x : Vertex d) :
    clusterEnergy ω U v x = clusterEnergy ω U w x := by
  by_cases hx : x ∈ U
  · simp only [clusterEnergy, if_pos hx, clusterGradSq_congr_on ω U v w h hx]
  · simp only [clusterEnergy, if_neg hx]

/-- The half-sum of squared open-edge differences is the squared source magnitude. -/
theorem gradNormIn_sq_eq_clusterEnergy (ω : Configuration d) (U : Finset (Vertex d))
    (v : Vertex d → ℝ) {x : Vertex d} (hx : x ∈ U) :
    gradNormIn (openGraph ω) U v x ^ 2 = clusterEnergy ω U v x := by
  rw [gradNormIn_openGraph_eq, Real.sq_sqrt (clusterGradSq_nonneg ω U v x)]
  simp only [clusterEnergy, if_pos hx]

/-- The centered unit-bond Meyers estimate for functions on the finite component. -/
theorem meyersCube_base_crossingCluster_finite (ω : Configuration d) {k : ℕ}
    (y r : Vertex d) (hd : 0 < d) (hk : 1 ≤ k)
    (hroot : (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω) r)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hM : GeneralDim.MeyersCube ε (K ^ (2 + ε)) ω k y)
    (u : FiniteClusterFun (centeredTripleComponent ω k y (r + center k y)))
    (hu : u ∈ finiteClusterHarmonicOn ω _
      (openInterior ω (centeredTripleComponent ω k y (r + center k y)))) :
    let U := centeredTripleComponent ω k y (r + center k y)
    let B := crossingClusterVertices ω ⟨k, idx k y⟩
    let g := gradNormIn (openGraph ω) U (fun x => finiteClusterEval U x u)
    ((∑ z ∈ B, g z ^ (2 + ε)) / (cube k y).card) ^ (1 / (2 + ε)) ≤
        K * ((∑ z ∈ U, g z ^ 2) / (enl 1 k y).card) ^ (1 / 2 : ℝ) ∧
      ((∑ z ∈ U, g z ^ 2) / (enl 1 k y).card = 0 →
        (∑ z ∈ B, g z ^ (2 + ε)) = 0) := by
  dsimp only
  let U := centeredTripleComponent ω k y (r + center k y)
  let B := crossingClusterVertices ω ⟨k, idx k y⟩
  let v : Vertex d → ℝ := fun x => finiteClusterEval U x u
  let g := gradNormIn (openGraph ω) U v
  have hBU : B ⊆ U := crossingClusterVertices_subset_centeredTripleComponent hd hk y r hroot
  have hv : ∀ (x : Vertex d) (hx : x ∈ U), v x = u ⟨x, hx⟩ :=
    fun _ hx => finiteClusterEval_apply_of_mem u hx
  have hh := (finiteClusterHarmonicOn_openInterior_iff ω U u v hv).mp hu
  have hnum : (∑ z ∈ B, g z ^ (2 + ε)) =
      ∑ z ∈ B, clusterEnergy ω U v z ^ (1 + ε / 2) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [← gradNormIn_sq_eq_clusterEnergy ω U v (hBU hz), ← Real.rpow_two,
      ← Real.rpow_mul (gradNormIn_nonneg _ _ _ _)]
    congr 1
    ring
  have hden : (∑ z ∈ U, g z ^ 2) = ∑ z ∈ U, clusterEnergy ω U v z := by
    exact Finset.sum_congr rfl fun z hz => gradNormIn_sq_eq_clusterEnergy ω U v hz
  have hm := meyersCube_base_crossingCluster ω y r hM v hh
  change (∑ z ∈ B, clusterEnergy ω U v z ^ (1 + ε / 2)) / (cube k y).card ≤
    K ^ (2 + ε) * ((∑ z ∈ U, clusterEnergy ω U v z) / (enl 1 k y).card) ^
      (1 + ε / 2) at hm
  rw [← hnum, ← hden] at hm
  have hA : 0 ≤ (∑ z ∈ B, g z ^ (2 + ε)) / (cube k y).card :=
    div_nonneg (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _)
      (Nat.cast_nonneg _)
  have hB : 0 ≤ (∑ z ∈ U, g z ^ 2) / (enl 1 k y).card :=
    div_nonneg (Finset.sum_nonneg fun z _ => sq_nonneg (g z)) (Nat.cast_nonneg _)
  constructor
  · exact meyers_root_le_of_power_le hA hB hK hε hm
  · intro hzero
    rw [hnum]
    apply sum_clusterEnergy_rpow_eq_zero_of_average_eq_zero ω U B v k y
      (show 1 + ε / 2 ≠ 0 by linarith)
    rwa [← hden]

end Rigidity.Proofs.Cluster
