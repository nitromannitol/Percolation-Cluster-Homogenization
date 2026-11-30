import PercolationClusterHomogenization.Proofs.Cluster.Caccioppoli
import PercolationClusterHomogenization.Proofs.Cluster.MeyersCluster
import PercolationClusterHomogenization.Proofs.Dirichlet.BoundaryCaccioppoli
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralPoincareZero
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuDirichlet

/-!
# Local Dirichlet energy on a crossing cluster
-/

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The difference from the boundary datum, set to zero outside the crossing cluster. -/
noncomputable def zeroTraceDifference (U : TriadicCube d) (u f : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  if x ∈ crossingClusterVertices ω U then u x - f x else 0

/-- The zero trace makes the extended difference have zero gradient on open edges that
leave the crossing cluster. -/
theorem zeroTraceDifference_sub_eq_zero_of_adj {U : TriadicCube d} (u f : Vertex d → ℝ)
    (huf : (fun x : ↥(crossingClusterVertices ω U) => u x.val - f x.val) ∈ cubeZeroBoundary ω U)
    {x y : Vertex d} (hxy : (openGraph ω).Adj x y)
    (hy : y ∉ crossingClusterVertices ω U) :
    zeroTraceDifference (ω := ω) U u f x - zeroTraceDifference (ω := ω) U u f y = 0 := by
  by_cases hx : x ∈ crossingClusterVertices ω U
  · have hyU : y ∉ U.vertices := fun h => hy (Rigidity.Dirichlet.mem_crossingClusterVertices_of_adj hx h hxy)
    have hxi : ¬ U.IsLatticeInterior x := fun h => hyU (h y (openGraph_le ω hxy))
    have hzero : u x - f x = 0 := huf ⟨x, hx⟩ hxi
    simp [zeroTraceDifference, hx, hy, hzero]
  · simp [zeroTraceDifference, hx, hy]

/-- A Lipschitz datum controls, together with the solution energy, the gradient of the
extended difference in any local box cluster. -/
theorem clusterGradSq_zeroTraceDifference_le {U : TriadicCube d} (u f : Vertex d → ℝ)
    (huf : (fun x : ↥(crossingClusterVertices ω U) => u x.val - f x.val) ∈ cubeZeroBoundary ω U)
    {Λ : ℝ} (hf : ∀ x ∈ crossingClusterVertices ω U, ∀ y ∈ crossingClusterVertices ω U,
      (openGraph ω).Adj x y → |f x - f y| ≤ Λ)
    (S : Finset (Vertex d)) (x : Vertex d) :
    clusterGradSq ω S (zeroTraceDifference (ω := ω) U u f) x ≤
      2 * (clusterEnergy ω (crossingClusterVertices ω U) u x + d * Λ ^ 2) := by
  let D := crossingClusterVertices ω U
  let w := zeroTraceDifference (ω := ω) U u f
  set N := (openGraph ω).neighborFinset x
  have hN : ∀ y ∈ N, (openGraph ω).Adj x y := fun y hy =>
    ((openGraph ω).mem_neighborFinset x y).1 hy
  have hle :
      ∑ y ∈ N.filter (· ∈ S), (w x - w y) ^ 2 ≤
        ∑ y ∈ N, (w x - w y) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  by_cases hx : x ∈ D
  · have hsum : ∑ y ∈ N, (w x - w y) ^ 2 = ∑ y ∈ N.filter (· ∈ D), (w x - w y) ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun y hy => ?_
      by_cases hyD : y ∈ D
      · rw [if_pos hyD]
      · rw [if_neg hyD, zeroTraceDifference_sub_eq_zero_of_adj u f huf (hN y hy) hyD, zero_pow (by decide)]
    have hterm : ∑ y ∈ N.filter (· ∈ D), (w x - w y) ^ 2 ≤
        2 * (∑ y ∈ N.filter (· ∈ D), (u x - u y) ^ 2) + 2 * (N.filter (· ∈ D)).card * Λ ^ 2 := by
      rw [mul_sum, show 2 * ((N.filter (· ∈ D)).card : ℝ) * Λ ^ 2 =
        ∑ y ∈ N.filter (· ∈ D), (2 : ℝ) * Λ ^ 2 by rw [sum_const, nsmul_eq_mul]; ring,
        ← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      have hadj := hN y (mem_filter.1 hy).1
      have hyD := (mem_filter.1 hy).2
      have hdata : (f x - f y) ^ 2 ≤ Λ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx y hyD hadj) _
      simp only [w, zeroTraceDifference,
        if_pos (show x ∈ crossingClusterVertices ω U from hx),
        if_pos (show y ∈ crossingClusterVertices ω U from hyD)]
      nlinarith only [hdata, sq_nonneg ((u x - u y) + (f x - f y))]
    have hCardNat : (N.filter (· ∈ D)).card ≤ 2 * d := by
      refine (card_filter_le _ _).trans ?_
      rw [show N = (openGraph ω).neighborFinset x from rfl, SimpleGraph.card_neighborFinset_eq_degree]
      exact openGraph_degree_le ω x
    have hCard : ((N.filter (· ∈ D)).card : ℝ) ≤ 2 * d := by exact_mod_cast hCardNat
    have hdata := mul_le_mul_of_nonneg_right hCard (sq_nonneg Λ)
    rw [hsum] at hle
    change (1 / 2) * (∑ y ∈ N.filter (· ∈ S), (w x - w y) ^ 2) ≤
      2 * (clusterEnergy ω D u x + d * Λ ^ 2)
    rw [clusterEnergy, if_pos hx]
    change (1 / 2) * (∑ y ∈ N.filter (· ∈ S), (w x - w y) ^ 2) ≤
      2 * ((1 / 2) * (∑ y ∈ N.filter (· ∈ D), (u x - u y) ^ 2) + d * Λ ^ 2)
    linarith only [hle, hterm, hdata]
  · have hzero : ∑ y ∈ N, (w x - w y) ^ 2 = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have hv : w y - w x = 0 :=
        zeroTraceDifference_sub_eq_zero_of_adj u f huf (hN y hy).symm hx
      rw [sub_eq_zero.mpr (sub_eq_zero.mp hv).symm, zero_pow (by decide)]
    change (1 / 2) * (∑ y ∈ N.filter (· ∈ S), (w x - w y) ^ 2) ≤
      2 * (clusterEnergy ω D u x + d * Λ ^ 2)
    rw [clusterEnergy, if_neg hx]
    linarith only [hle, hzero, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (sq_nonneg Λ)]

end Rigidity.Proofs.Cluster

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

private theorem sum_cluster_edges_eq_sum_subtype (U : Finset (Vertex d)) (F : Vertex d → Vertex d → ℝ) :
    (∑ x ∈ U, ∑ y ∈ (clusterGraph ω U).neighborFinset x, F x y) =
      ∑ (x : ↥U), ∑ (y : ↥U), if (openGraph ω).Adj x.val y.val then F x.val y.val else 0 := by
  calc
    _ = ∑ x ∈ U, ∑ y ∈ U, if (openGraph ω).Adj x y then F x y else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [clusterGraph_neighborFinset ω U hx, ← sum_filter]
      congr 1
      ext y
      simp [and_comm]
    _ = _ := by
      symm
      rw [← Finset.sum_coe_sort U]
      refine sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort U]

/-- Local Dirichlet energy is bounded by the squared zero-trace difference in the region
where the cutoff changes and by the energy of a Lipschitz datum on the support of the cutoff. -/
theorem sum_clusterGradSq_le_of_dirichlet_cutoff {U : TriadicCube d} (u f η : Vertex d → ℝ)
    {S W : Finset (Vertex d)} {r Λ : ℝ} (hr : 1 ≤ r)
    (hW : W ⊆ crossingClusterVertices ω U)
    (hu : (fun x : ↥(crossingClusterVertices ω U) => u x.val) ∈ cubeHarmonic ω U)
    (htrace : ∀ (x : ↥(crossingClusterVertices ω U)), ¬ U.IsLatticeInterior x.val →
      η x.val = 0 ∨ u x.val = f x.val)
    (hη : ∀ x, |η x| ≤ 1) (hηW : ∀ x ∈ W, η x = 1)
    (hηS : ∀ x ∈ crossingClusterVertices ω U, η x ≠ 0 → x ∈ S)
    (hchange : ∀ x ∈ crossingClusterVertices ω U, ∀ y,
      (openGraph ω).Adj x y → η x ≠ η y → x ∈ S)
    (hlip : ∀ x y, (openGraph ω).Adj x y → |η x - η y| ≤ 1 / r)
    (hf : ∀ x ∈ crossingClusterVertices ω U, ∀ y ∈ crossingClusterVertices ω U,
      (openGraph ω).Adj x y → |f x - f y| ≤ Λ) :
    ∑ x ∈ W, clusterGradSq ω (crossingClusterVertices ω U) u x ≤
      16 * d / r ^ 2 * (∑ x ∈ S, (u x - f x) ^ 2) + 4 * d * S.card * Λ ^ 2 := by
  let D := crossingClusterVertices ω U
  let G := clusterGraph ω D
  let w : Vertex d → ℝ := fun x => u x - f x
  let T : CubeFun ω U := fun x => η x.val ^ 2 * w x.val
  let uu : CubeFun ω U := fun x => u x.val
  have hT : T ∈ cubeZeroBoundary ω U := by
    intro x hx
    change η x.val ^ 2 * (u x.val - f x.val) = 0
    rcases htrace x hx with hη' | huf
    · simp [hη']
    · simp [huf]
  have hEq := cubeForm_eq_zero_of_mem hT hu
  change cubeForm ω U T uu = 0 at hEq
  rw [cubeForm_apply] at hEq
  have hTest :
      ∑ x ∈ D, ∑ y ∈ G.neighborFinset x,
        (η x ^ 2 * w x - η y ^ 2 * w y) * (u x - u y) = 0 := by
    rw [sum_cluster_edges_eq_sum_subtype]
    linarith only [show (1 / 2 : ℝ) * (∑ (x : ↥D), ∑ (y : ↥D),
      if (openGraph ω).Adj x.val y.val then
        (η x.val ^ 2 * w x.val - η y.val ^ 2 * w y.val) * (u x.val - u y.val)
      else 0) = 0 from hEq]
  have hpt (x y : Vertex d) :
      η x ^ 2 * (u x - u y) ^ 2 ≤
        (η x ^ 2 * w x - η y ^ 2 * w y) * (u x - u y) +
        1 / 2 * (η x ^ 2 * (u x - u y) ^ 2) +
        4 * ((η x - η y) ^ 2 * (w x ^ 2 + w y ^ 2)) +
        (η x ^ 2 + (η x - η y) ^ 2) * (f x - f y) ^ 2 := by
    have h := Rigidity.Dirichlet.sq_mul_sq_le_boundary (η x) (η y) (w x) (w y) (f x - f y)
    rw [show w x - w y + (f x - f y) = u x - u y by dsimp [w]; ring] at h
    exact h
  have hsum := sum_le_sum fun x (_ : x ∈ D) =>
    sum_le_sum fun y (_ : y ∈ G.neighborFinset x) => hpt x y
  simp only [sum_add_distrib, ← mul_sum, hTest, zero_add] at hsum
  have hleft :
      ∑ x ∈ W, clusterGradSq ω D u x ≤
        (1 / 2) * ∑ x ∈ D, ∑ y ∈ G.neighborFinset x, η x ^ 2 * (u x - u y) ^ 2 := by
    simp only [mul_sum]
    calc
      _ = ∑ x ∈ W, ∑ y ∈ G.neighborFinset x, (1 / 2 : ℝ) * (η x ^ 2 * (u x - u y) ^ 2) := by
        refine sum_congr rfl fun x hx => ?_
        rw [clusterGradSq, ← clusterGraph_neighborFinset ω D (hW hx), hηW x hx]
        simp [G, mul_sum]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hW (fun x _ _ => by positivity)
  have hdeg (x : Vertex d) : G.degree x ≤ 2 * d :=
    (SimpleGraph.degree_le_of_le (restrictGraph_le _ _)).trans (openGraph_degree_le ω x)
  have hCount := sum_cutoff_change_le (G := G) D η w hdeg (fun _ _ _ hadj _ => hadj.2.2)
  have hChangeBound :
      ∑ x ∈ D, ∑ y ∈ G.neighborFinset x, (η x - η y) ^ 2 * (w x ^ 2 + w y ^ 2) ≤
        (1 / r) ^ 2 * (2 * ((2 * d : ℕ) : ℝ) * ∑ x ∈ S, w x ^ 2) := by
    calc
      _ ≤ (1 / r) ^ 2 * (∑ x ∈ D, ∑ y ∈ G.neighborFinset x,
          if η x = η y then 0 else w x ^ 2 + w y ^ 2) := by
        simp only [mul_sum]
        refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
        by_cases heq : η x = η y
        · simp [heq]
        rw [if_neg heq]
        have hadj := (G.mem_neighborFinset x y).1 hy
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (η x - η y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlip x y hadj.1) _
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hCount.trans ?_) (sq_nonneg _)
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          (fun x _ _ => sq_nonneg (w x))) (by positivity)
        intro x hx
        obtain ⟨y, hadj, hne⟩ := (mem_filter.1 hx).2
        exact hchange x (mem_filter.1 hx).1 y hadj.1 hne
  have hData :
      ∑ x ∈ D, ∑ y ∈ G.neighborFinset x, (η x ^ 2 + (η x - η y) ^ 2) * (f x - f y) ^ 2 ≤
        2 * ((2 * d : ℕ) : ℝ) * S.card * Λ ^ 2 := by
    calc
      _ ≤ ∑ x ∈ D, if x ∈ S then (2 * ((2 * d : ℕ) : ℝ) * Λ ^ 2) else 0 := by
        refine sum_le_sum fun x hxD => ?_
        split_ifs with hx
        · calc
            _ ≤ ∑ y ∈ G.neighborFinset x, 2 * Λ ^ 2 := by
              refine sum_le_sum fun y hy => ?_
              have hadj := (G.mem_neighborFinset x y).1 hy
              have hηsq : η x ^ 2 ≤ 1 := by
                rw [← sq_abs (η x)]
                simpa using pow_le_pow_left₀ (abs_nonneg _) (hη x) 2
              have hDiff : (η x - η y) ^ 2 ≤ 1 := by
                rw [← sq_abs (η x - η y)]
                have habs := (hlip x y hadj.1).trans (div_le_one (by positivity : 0 < r) |>.2 hr)
                simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2
              have hfsq : (f x - f y) ^ 2 ≤ Λ ^ 2 := by
                rw [← sq_abs (f x - f y)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hf x hxD y hadj.2.2 hadj.1) _
              exact mul_le_mul (by linarith only [hηsq, hDiff]) hfsq (sq_nonneg _) (by norm_num)
            _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
              have hdeg' : (G.degree x : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast hdeg x
              calc
                _ ≤ ((2 * d : ℕ) : ℝ) * (2 * Λ ^ 2) :=
                  mul_le_mul_of_nonneg_right hdeg' (by positivity)
                _ = _ := by ring
        · rw [sum_eq_zero]
          intro y hy
          have hadj := ((G.mem_neighborFinset x y).1 hy).1
          have hz : η x = 0 := by by_contra hn; exact hx (hηS x hxD hn)
          have he : η x = η y := by by_contra hn; exact hx (hchange x hxD y hadj hn)
          rw [sub_eq_zero.mpr he, hz]
          norm_num
      _ ≤ _ := by
        rw [← sum_filter]
        calc
          _ ≤ ∑ x ∈ S, (2 * ((2 * d : ℕ) : ℝ) * Λ ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.1 hx).2)
              (fun _ _ _ => by positivity)
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hCoeff :
      4 * ((1 / r) ^ 2 * (2 * ((2 * d : ℕ) : ℝ) * ∑ x ∈ S, w x ^ 2)) =
        16 * d / r ^ 2 * (∑ x ∈ S, (u x - f x) ^ 2) := by
    push_cast
    simp only [w]
    ring
  have hData' : (∑ x ∈ D, ∑ y ∈ G.neighborFinset x,
      (η x ^ 2 + (η x - η y) ^ 2) * (f x - f y) ^ 2) ≤ 4 * d * S.card * Λ ^ 2 := by
    refine hData.trans_eq ?_
    push_cast
    ring
  simp only [← mul_sum] at hleft
  change (∑ x ∈ W, clusterGradSq ω D u x) ≤ _
  linarith only [hleft, hsum, hChangeBound, hData', hCoeff]

end Rigidity.Proofs.Cluster
