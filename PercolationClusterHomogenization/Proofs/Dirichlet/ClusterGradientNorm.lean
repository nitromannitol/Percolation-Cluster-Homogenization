import PercolationClusterHomogenization.Proofs.Dirichlet.ClusterDirichletBounds
import PercolationClusterHomogenization.Proofs.Regularity.GeneralGradNormBound

/-!
# The gradient norm of a cluster Dirichlet solution
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
  Rigidity.Proofs.Regularity
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

private theorem sum_clusterGradSq_eq_restricted_cubeForm (U : TriadicCube d)
    (v : Vertex d → ℝ) :
    let D := crossingClusterVertices ω U
    ∑ x ∈ D, clusterGradSq ω D v x = cubeForm ω U (fun x => v x.val) (fun x => v x.val) := by
  dsimp only
  rw [← sum_clusterGradSq_eq_cubeForm]
  refine sum_congr rfl fun x hx => ?_
  unfold clusterGradSq
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [cubeExtend_apply_of_mem _ hx, cubeExtend_apply_of_mem _ (mem_filter.1 hy).2]

private theorem cubeForm_le_card_mul_of_lipschitz_datum (m : ℕ) (u f : Vertex d → ℝ) {Λ : ℝ}
    (hu : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val) ∈ cubeHarmonic ω ⟨m, 0⟩)
    (huf : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val - f x.val) ∈
      cubeZeroBoundary ω ⟨m, 0⟩)
    (hf : ∀ x ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
      ∀ y ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
        (openGraph ω).Adj x y → |f x - f y| ≤ Λ) :
    cubeForm ω ⟨m, 0⟩ (fun x => u x.val) (fun x => u x.val) ≤
      ((crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d)).card : ℝ) *
        (d * Λ ^ 2) := by
  let U : TriadicCube d := ⟨m, 0⟩
  let D := crossingClusterVertices ω U
  let a : ℝ := d * Λ ^ 2
  have hE : ∑ x ∈ D, clusterGradSq ω D u x ≤ ∑ x ∈ D, clusterGradSq ω D f x := by
    rw [sum_clusterGradSq_eq_restricted_cubeForm U u, sum_clusterGradSq_eq_restricted_cubeForm U f]
    exact cubeForm_self_le_of_eq_on_boundary hu huf
  have hpt (x : Vertex d) (hx : x ∈ D) : clusterGradSq ω D f x ≤ a := by
    let N := (openGraph ω).neighborFinset x
    have hCard : ((N.filter (· ∈ D)).card : ℝ) ≤ 2 * d := by
      have hle := (card_filter_le (s := N) (· ∈ D)).trans (show N.card ≤ 2 * d by
        rw [show N = (openGraph ω).neighborFinset x from rfl, SimpleGraph.card_neighborFinset_eq_degree]
        exact openGraph_degree_le ω x)
      exact_mod_cast hle
    have hterm (y : Vertex d) (hy : y ∈ N.filter (· ∈ D)) : (f x - f y) ^ 2 ≤ Λ ^ 2 := by
      obtain ⟨hy, hyD⟩ := mem_filter.1 hy
      have hadj := ((openGraph ω).mem_neighborFinset x y).1 hy
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx y hyD hadj) _
    change (1 / 2) * (∑ y ∈ N.filter (· ∈ D), (f x - f y) ^ 2) ≤ a
    calc
      _ ≤ (1 / 2) * (∑ _y ∈ N.filter (· ∈ D), Λ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)
      _ ≤ a := by
        rw [sum_const, nsmul_eq_mul]
        dsimp only [a]
        nlinarith only [mul_le_mul_of_nonneg_right hCard (sq_nonneg Λ)]

  rw [← sum_clusterGradSq_eq_restricted_cubeForm ⟨m, 0⟩ u]
  calc
    _ ≤ ∑ x ∈ D, clusterGradSq ω D f x := hE
    _ ≤ ∑ _x ∈ D, a := sum_le_sum hpt
    _ = (D.card : ℝ) * a := by rw [sum_const, nsmul_eq_mul]

/-- The Dirichlet energy of a crossing-cluster solution with Lipschitz datum. -/
theorem cubeForm_le_of_lipschitz_datum (m : ℕ) (u f : Vertex d → ℝ) {Λ : ℝ}
    (hu : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val) ∈ cubeHarmonic ω ⟨m, 0⟩)
    (huf : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val - f x.val) ∈
      cubeZeroBoundary ω ⟨m, 0⟩)
    (hf : ∀ x ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
      ∀ y ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
        (openGraph ω).Adj x y → |f x - f y| ≤ Λ) :
    cubeForm ω ⟨m, 0⟩ (fun x => u x.val) (fun x => u x.val) ≤
      (d : ℝ) * Λ ^ 2 * ((3 : ℝ) ^ m) ^ d := by
  let U : TriadicCube d := ⟨m, 0⟩
  let D := crossingClusterVertices ω U
  let a : ℝ := d * Λ ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hCard : (D.card : ℝ) ≤ ((3 : ℝ) ^ m) ^ d := by
    have h := card_le_card (show D ⊆ U.toIntegerCube.vertices from filter_subset _ _)
    have h' : (D.card : ℝ) ≤ U.toIntegerCube.vertices.card := by exact_mod_cast h
    rwa [IntegerCube.card_vertices_eq, Nat.cast_pow, U.cast_size_toIntegerCube] at h'
  exact (cubeForm_le_card_mul_of_lipschitz_datum m u f hu huf hf).trans
    ((mul_le_mul_of_nonneg_right hCard ha).trans_eq (by dsimp [a]; ring))

/-- The mean of the augmented energy is bounded by the square of the Lipschitz constant
of the Dirichlet datum. -/
theorem avg_augmented_dirichlet_energy_le (m : ℕ) (u f : Vertex d → ℝ) {Λ : ℝ}
    (hu : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val) ∈ cubeHarmonic ω ⟨m, 0⟩)
    (huf : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val - f x.val) ∈
      cubeZeroBoundary ω ⟨m, 0⟩)
    (hf : ∀ x ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
      ∀ y ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
        (openGraph ω).Adj x y → |f x - f y| ≤ Λ) :
    let G (x : Vertex d) := 2 * (clusterEnergy ω (crossingClusterVertices ω ⟨m, 0⟩) u x + d * Λ ^ 2)
    avg (enl 1 m (0 : Vertex d)) G ≤ 4 * d * Λ ^ 2 := by
  dsimp only
  let U : TriadicCube d := ⟨m, 0⟩
  let D := crossingClusterVertices ω U
  let B := enl 1 m (0 : Vertex d)
  let a : ℝ := d * Λ ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hDB : D ⊆ B := fun x hx => cube_subset_enl 1 m 0
    (mem_cube_zero_of_mem_cubeFinset (mem_cubeFinset_of_mem_crossingClusterVertices hx))
  have hE' : ∑ x ∈ B, clusterEnergy ω D u x ≤ (B.card : ℝ) * a := by
    have he : B.filter (· ∈ D) = D := by
      ext x
      exact ⟨fun hx => (mem_filter.1 hx).2, fun hx => mem_filter.2 ⟨hDB hx, hx⟩⟩
    rw [show (∑ x ∈ B, clusterEnergy ω D u x) = ∑ x ∈ D, clusterGradSq ω D u x by
      have he' : (∑ x ∈ B.filter (· ∈ D), clusterGradSq ω D u x) =
          ∑ x ∈ B, clusterEnergy ω D u x := by rw [sum_filter]; rfl
      rwa [he, eq_comm] at he']
    rw [sum_clusterGradSq_eq_restricted_cubeForm U u]
    exact (cubeForm_le_card_mul_of_lipschitz_datum m u f hu huf hf).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hDB) ha)
  have hBpos : 0 < (B.card : ℝ) := by dsimp [B]; rw [card_enl]; positivity
  have he : 4 * (d : ℝ) * Λ ^ 2 = 4 * a := by dsimp [a]; ring
  rw [he]
  change avg B (fun x => 2 * (clusterEnergy ω D u x + a)) ≤ 4 * a
  rw [avg, div_le_iff₀ hBpos, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  linarith only [hE']

/-- An estimate for the power average of the augmented energy gives the gradient norm used
in the homogenization error theorem. -/
theorem cubeGradNorm_le_of_augmented_energy (m : ℕ) (u : Vertex d → ℝ) {a q C : ℝ}
    (ha : 0 ≤ a) (hq : 0 < q) (hC : 0 ≤ C)
    (hM : let G (x : Vertex d) := 2 * (clusterEnergy ω (crossingClusterVertices ω ⟨m, 0⟩) u x + a)
      avg (cube m (0 : Vertex d)) (fun x => G x ^ q) ≤ C * avg (enl 1 m (0 : Vertex d)) G ^ q)
    {B : ℝ} (hB : 0 ≤ B)
    (hE : avg (enl 1 m (0 : Vertex d))
      (fun x => 2 * (clusterEnergy ω (crossingClusterVertices ω ⟨m, 0⟩) u x + a)) ≤ B) :
    cubeGradNorm ω m (2 * q) u ≤ C ^ (1 / (2 * q)) * √B := by
  let D := crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d)
  let G (x : Vertex d) := 2 * (clusterEnergy ω D u x + a)
  have hG : ∀ x, 0 ≤ G x := fun x => mul_nonneg (by norm_num)
    (add_nonneg (clusterEnergy_nonneg _ _ _ _) ha)
  have hDC : D ⊆ cube m 0 := fun x hx =>
    mem_cube_zero_of_mem_cubeFinset (mem_cubeFinset_of_mem_crossingClusterVertices hx)
  have hMt : avg (cube m (0 : Vertex d)) (fun x => G x ^ q) ≤ C * B ^ q :=
    hM.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (sum_nonneg fun x _ => hG x) (Nat.cast_nonneg _)) hE hq.le) hC)
  have hsum : ∑ x ∈ D, gradNormIn (openGraph ω) D u x ^ (2 * q) ≤
      ∑ x ∈ cube m 0, G x ^ q := by
    calc
      _ ≤ ∑ x ∈ D, G x ^ q := by
        refine sum_le_sum fun x hx => ?_
        rw [Real.rpow_mul (gradNormIn_nonneg _ _ _ _), Real.rpow_two, gradNormIn_openGraph_eq,
          Real.sq_sqrt (clusterGradSq_nonneg _ _ _ _)]
        apply Real.rpow_le_rpow (clusterGradSq_nonneg _ _ _ _) _ hq.le
        dsimp only [G]
        rw [show clusterEnergy ω D u x = clusterGradSq ω D u x from if_pos hx]
        linarith only [clusterGradSq_nonneg ω D u x, ha]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hDC (fun x _ _ => Real.rpow_nonneg (hG x) _)
  have hN := card_cube m (0 : Vertex d)
  rw [avg, hN] at hMt
  have h := (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ ((3 : ℝ) ^ m) ^ d)).trans hMt
  unfold cubeGradNorm
  exact (Real.rpow_le_rpow (div_nonneg
      (sum_nonneg fun x _ => Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _) (by positivity))
      h (by positivity)).trans_eq (by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
          show q * (1 / (2 * q)) = 1 / 2 by field_simp,
          ← Real.sqrt_eq_rpow])

end Rigidity.Dirichlet
