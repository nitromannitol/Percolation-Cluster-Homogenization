import PercolationClusterHomogenization.Proofs.Conductance.DirichletBoundedEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.ClusterBoundaryEnergy

/-!
# Local Dirichlet energy on a crossing cluster with conductances

The weighted version of `sum_clusterGradSq_le_of_dirichlet_cutoff` of `ClusterBoundaryEnergy`
(the Caccioppoli step up to the boundary). The solution is `envCubeHarmonic`, tested against the
cutoff times the difference to the datum. The energy `clusterGradSq` of the statement is the unit
one; the conductances `c(x, y) ∈ {0} ∪ [λ, 1]` give the comparison
`λ (u x - u y)² ≤ c(x, y) (u x - u y)²` on open edges on the left and `c ≤ 1` on the right, so the
unit bound acquires the factor `λ⁻¹`. The functions `zeroTraceDifference` and
`clusterGradSq_zeroTraceDifference_le` do not involve the conductances (`envCubeZeroBoundary` and
`cubeZeroBoundary` have the same carrier) and are reused.
-/

namespace Rigidity.Conductance

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- A sum over a set weighted by the conductances is at most the sum over the neighbours in the
cluster graph, for a nonnegative function. -/
theorem sum_edgeConductance_mul_le (a : Environment d lam) (D : Finset (Vertex d)) {x : Vertex d}
    (hx : x ∈ D) (g : Vertex d → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ D, edgeConductance a x y * g y ≤
      ∑ y ∈ (clusterGraph (openEdges a) D).neighborFinset x, g y := by
  have hset : (clusterGraph (openEdges a) D).neighborFinset x =
      D.filter (fun y => (openGraph (openEdges a)).Adj x y) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, restrictGraph_adj]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hx, h.1⟩⟩
  rw [hset, ← Finset.sum_filter_of_ne (s := D) (p := fun y => (openGraph (openEdges a)).Adj x y)
    (f := fun y => edgeConductance a x y * g y)]
  · refine Finset.sum_le_sum fun y _ => ?_
    exact mul_le_of_le_one_left (hg y) (edgeConductance_mem_Icc a x y).2
  · intro y _ hne
    by_contra hadj
    rw [edgeConductance_eq_ite_openGraph, if_neg hadj] at hne
    simp at hne

/-- Local weighted Dirichlet energy is bounded by the squared zero-trace difference in the region
where the cutoff changes and by the energy of a Lipschitz datum on the support of the cutoff. The
unit bound is multiplied by `λ⁻¹`. -/
theorem sum_clusterGradSq_le_of_dirichlet_cutoff_env {a : Environment d lam} {U : TriadicCube d}
    (u f η : Vertex d → ℝ)
    {S W : Finset (Vertex d)} {r Λ : ℝ} (hr : 1 ≤ r)
    (hW : W ⊆ crossingClusterVertices (openEdges a) U)
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x.val) ∈ envCubeHarmonic a U)
    (htrace : ∀ (x : ↥(crossingClusterVertices (openEdges a) U)), ¬ U.IsLatticeInterior x.val →
      η x.val = 0 ∨ u x.val = f x.val)
    (hη : ∀ x, |η x| ≤ 1) (hηW : ∀ x ∈ W, η x = 1)
    (hηS : ∀ x ∈ crossingClusterVertices (openEdges a) U, η x ≠ 0 → x ∈ S)
    (hchange : ∀ x ∈ crossingClusterVertices (openEdges a) U, ∀ y,
      (openGraph (openEdges a)).Adj x y → η x ≠ η y → x ∈ S)
    (hlip : ∀ x y, (openGraph (openEdges a)).Adj x y → |η x - η y| ≤ 1 / r)
    (hf : ∀ x ∈ crossingClusterVertices (openEdges a) U,
      ∀ y ∈ crossingClusterVertices (openEdges a) U,
      (openGraph (openEdges a)).Adj x y → |f x - f y| ≤ Λ) :
    ∑ x ∈ W, clusterGradSq (openEdges a) (crossingClusterVertices (openEdges a) U) u x ≤
      (lam : ℝ)⁻¹ * (16 * d / r ^ 2 * (∑ x ∈ S, (u x - f x) ^ 2) + 4 * d * S.card * Λ ^ 2) := by
  let D := crossingClusterVertices (openEdges a) U
  let G := clusterGraph (openEdges a) D
  let w : Vertex d → ℝ := fun x => u x - f x
  let T : CubeFun (openEdges a) U := fun x => η x.val ^ 2 * w x.val
  let uu : CubeFun (openEdges a) U := fun x => u x.val
  let c := edgeConductance a
  have hl : (0 : ℝ) < lam := lam.2.1
  have hT : T ∈ envCubeZeroBoundary a U := by
    intro x hx
    change η x.val ^ 2 * (u x.val - f x.val) = 0
    rcases htrace x hx with hη' | huf
    · simp [hη']
    · simp [huf]
  have hEq := envForm_eq_zero_of_mem_envCubeZeroBoundary hT hu
  change envForm a D T uu = 0 at hEq
  rw [envForm_apply] at hEq
  have hTest : ∑ x ∈ D, ∑ y ∈ D, (η x ^ 2 * w x - η y ^ 2 * w y) * c x y * (u x - u y) = 0 := by
    have e : ∑ x ∈ D, ∑ y ∈ D, (η x ^ 2 * w x - η y ^ 2 * w y) * c x y * (u x - u y) =
        ∑ x : ↥D, ∑ y : ↥D, (η x.val ^ 2 * w x.val - η y.val ^ 2 * w y.val) * c x.val y.val *
          (u x.val - u y.val) := by
      rw [← Finset.sum_coe_sort D]
      refine sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort D]
    rw [e]
    linarith only [show (1 / 2 : ℝ) * ∑ x : ↥D, ∑ y : ↥D,
      (η x.val ^ 2 * w x.val - η y.val ^ 2 * w y.val) * c x.val y.val * (u x.val - u y.val) = 0
      from hEq]
  have hpt (x y : Vertex d) :
      c x y * (η x ^ 2 * (u x - u y) ^ 2) ≤
        (η x ^ 2 * w x - η y ^ 2 * w y) * c x y * (u x - u y) +
        1 / 2 * (c x y * (η x ^ 2 * (u x - u y) ^ 2)) +
        4 * (c x y * ((η x - η y) ^ 2 * (w x ^ 2 + w y ^ 2))) +
        c x y * ((η x ^ 2 + (η x - η y) ^ 2) * (f x - f y) ^ 2) := by
    have h := Rigidity.Dirichlet.sq_mul_sq_le_boundary (η x) (η y) (w x) (w y) (f x - f y)
    rw [show w x - w y + (f x - f y) = u x - u y by dsimp [w]; ring] at h
    have hc := (edgeConductance_mem_Icc a x y).1
    have h' := mul_le_mul_of_nonneg_left h hc
    change _ ≤ _ at h'
    nlinarith only [h']
  have hsum := sum_le_sum fun x (_ : x ∈ D) =>
    sum_le_sum fun y (_ : y ∈ D) => hpt x y
  simp only [sum_add_distrib, ← mul_sum, hTest, zero_add] at hsum
  have hleft :
      ∑ x ∈ W, clusterGradSq (openEdges a) D u x ≤
        (lam : ℝ)⁻¹ * ((1 / 2) * ∑ x ∈ D, ∑ y ∈ D, c x y * (η x ^ 2 * (u x - u y) ^ 2)) := by
    have hpt' (x : Vertex d) (hx : x ∈ W) : clusterGradSq (openEdges a) D u x ≤
        (lam : ℝ)⁻¹ * ((1 / 2) * ∑ y ∈ D, c x y * (η x ^ 2 * (u x - u y) ^ 2)) := by
      rw [clusterGradSq, hηW x hx]
      simp only [one_pow, one_mul]
      have hterm : ∑ y ∈ ((openGraph (openEdges a)).neighborFinset x).filter (· ∈ D),
          (u x - u y) ^ 2 ≤ ∑ y ∈ D, (lam : ℝ)⁻¹ * (c x y * (u x - u y) ^ 2) := by
        calc
          _ ≤ ∑ y ∈ ((openGraph (openEdges a)).neighborFinset x).filter (· ∈ D),
              (lam : ℝ)⁻¹ * (c x y * (u x - u y) ^ 2) := by
            refine sum_le_sum fun y hy => ?_
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 hy).1
            have h1 := lam_le_edgeConductance a hadj
            have : 1 ≤ (lam : ℝ)⁻¹ * c x y := by
              rw [← div_eq_inv_mul, le_div_iff₀ hl]; linarith
            nlinarith only [this, sq_nonneg (u x - u y)]
          _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.1 hy).2) fun y _ _ => ?_
            exact mul_nonneg (inv_nonneg.2 hl.le)
              (mul_nonneg (edgeConductance_mem_Icc a x y).1 (sq_nonneg _))
      calc _ ≤ 1 / 2 * ∑ y ∈ D, (lam : ℝ)⁻¹ * (c x y * (u x - u y) ^ 2) :=
            mul_le_mul_of_nonneg_left hterm (by norm_num)
        _ = _ := by rw [← Finset.mul_sum, mul_left_comm]
    calc
      _ ≤ ∑ x ∈ W, (lam : ℝ)⁻¹ * ((1 / 2) * ∑ y ∈ D, c x y * (η x ^ 2 * (u x - u y) ^ 2)) :=
        sum_le_sum hpt'
      _ ≤ ∑ x ∈ D, (lam : ℝ)⁻¹ * ((1 / 2) * ∑ y ∈ D, c x y * (η x ^ 2 * (u x - u y) ^ 2)) :=
        sum_le_sum_of_subset_of_nonneg hW (fun x _ _ =>
          mul_nonneg (inv_nonneg.2 hl.le) (mul_nonneg (by norm_num)
            (sum_nonneg fun y _ => mul_nonneg (edgeConductance_mem_Icc a x y).1
              (mul_nonneg (sq_nonneg _) (sq_nonneg _)))))
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hdeg (x : Vertex d) : G.degree x ≤ 2 * d :=
    (SimpleGraph.degree_le_of_le (restrictGraph_le _ _)).trans (openGraph_degree_le _ x)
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
  have hChangeBound' :
      ∑ x ∈ D, ∑ y ∈ D, c x y * ((η x - η y) ^ 2 * (w x ^ 2 + w y ^ 2)) ≤
        (1 / r) ^ 2 * (2 * ((2 * d : ℕ) : ℝ) * ∑ x ∈ S, w x ^ 2) :=
    (sum_le_sum fun x hx => sum_edgeConductance_mul_le a D hx
      (fun y => (η x - η y) ^ 2 * (w x ^ 2 + w y ^ 2))
      (fun y => by positivity)).trans hChangeBound
  have hData' :
      ∑ x ∈ D, ∑ y ∈ D, c x y * ((η x ^ 2 + (η x - η y) ^ 2) * (f x - f y) ^ 2) ≤
        2 * ((2 * d : ℕ) : ℝ) * S.card * Λ ^ 2 :=
    (sum_le_sum fun x hx => sum_edgeConductance_mul_le a D hx
      (fun y => (η x ^ 2 + (η x - η y) ^ 2) * (f x - f y) ^ 2)
      (fun y => by positivity)).trans hData
  have hCoeff :
      4 * ((1 / r) ^ 2 * (2 * ((2 * d : ℕ) : ℝ) * ∑ x ∈ S, w x ^ 2)) =
        16 * d / r ^ 2 * (∑ x ∈ S, (u x - f x) ^ 2) := by
    push_cast
    simp only [w]
    ring
  have hData'' : 2 * ((2 * d : ℕ) : ℝ) * S.card * Λ ^ 2 = 4 * d * S.card * Λ ^ 2 := by
    push_cast
    ring
  refine hleft.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hl.le))
  linarith only [hsum, hChangeBound', hData', hCoeff, hData'']

end Rigidity.Conductance
