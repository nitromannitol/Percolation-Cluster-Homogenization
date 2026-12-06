import PercolationClusterHomogenization.Proofs.Conductance.DirichletReverseHolderEnv
import PercolationClusterHomogenization.Proofs.Conductance.DirichletLipschitzEnv
import PercolationClusterHomogenization.Proofs.Conductance.RestrictQuadEnv
import PercolationClusterHomogenization.Proofs.Cluster.DirichletMeyersBoxes
import PercolationClusterHomogenization.Proofs.Dirichlet.ClusterGradientNorm

/-!
# Boundary Meyers estimate with a mesoscopic cutoff, with conductances

The weighted version of `DirichletMeyers`. The unit energy `clusterEnergy` of a solution of the
weighted Dirichlet problem with Lipschitz datum is at most `λ⁻¹` times its weighted energy
(`cubeForm_le_inv_lam_mul_envForm`), which is at most the weighted energy of the datum
(`envForm_le_card_mul_of_lipschitz_datum`). The mean of the augmented energy is thus at most
`4 d λ⁻¹ Λ²`, and the reverse Hölder inequality of `DirichletReverseHolderEnv` holds with a
constant `A` depending on `λ`. The exponents `q`, `e` and the cutoff `k₀` do not depend on the
environment, and the constant is `C = M^{1/(2q)} √(4 d λ⁻¹)`, with `M` the constant of
`meyers_triadic_uniform_moment_rate` for `A` (the unit constant has `√(4 d)`). The definition
`DirichletMeyersBoxes` and the lemma
`cubeGradNorm_le_of_augmented_energy` do not involve the conductances and are reused.
-/

namespace Rigidity.Conductance

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Dirichlet
  Rigidity.Proofs.Regularity
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The sum of the gradient squares of a function over the crossing cluster is the unit Dirichlet
form of its restriction. -/
theorem sum_clusterGradSq_eq_restricted_cubeForm_env {a : Environment d lam} (U : TriadicCube d)
    (v : Vertex d → ℝ) :
    let D := crossingClusterVertices (openEdges a) U
    ∑ x ∈ D, clusterGradSq (openEdges a) D v x =
      cubeForm (openEdges a) U (fun x => v x.val) (fun x => v x.val) := by
  dsimp only
  rw [← sum_clusterGradSq_eq_cubeForm]
  refine sum_congr rfl fun x hx => ?_
  unfold clusterGradSq
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [cubeExtend_apply_of_mem _ hx, cubeExtend_apply_of_mem _ (mem_filter.1 hy).2]

/-- The mean of the augmented energy of a weighted Dirichlet solution is bounded by the square of
the Lipschitz constant of the datum, times `4 d λ⁻¹`. -/
theorem avg_augmented_envDirichlet_energy_le {a : Environment d lam} (m : ℕ) (u f : Vertex d → ℝ)
    {Λ : ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val) ∈
      envCubeHarmonic a ⟨m, 0⟩)
    (huf : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val - f x.val) ∈
      envCubeZeroBoundary a ⟨m, 0⟩)
    (hf : ∀ x ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
      ∀ y ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
        (openGraph (openEdges a)).Adj x y → |f x - f y| ≤ Λ) :
    let G (x : Vertex d) := 2 * (clusterEnergy (openEdges a)
      (crossingClusterVertices (openEdges a) ⟨m, 0⟩) u x + d * Λ ^ 2)
    avg (enl 1 m (0 : Vertex d)) G ≤ 4 * d * (lam : ℝ)⁻¹ * Λ ^ 2 := by
  dsimp only
  let U : TriadicCube d := ⟨m, 0⟩
  let D := crossingClusterVertices (openEdges a) U
  let B := enl 1 m (0 : Vertex d)
  let c : ℝ := d * Λ ^ 2
  have hl : (0 : ℝ) < lam := lam.2.1
  have hℓ : 1 ≤ (lam : ℝ)⁻¹ := one_le_inv_iff₀.2 ⟨hl, lam.2.2⟩
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hDB : D ⊆ B := fun x hx => cube_subset_enl 1 m 0
    (mem_cube_zero_of_mem_cubeFinset (mem_cubeFinset_of_mem_crossingClusterVertices hx))
  have hE' : ∑ x ∈ B, clusterEnergy (openEdges a) D u x ≤ (B.card : ℝ) * ((lam : ℝ)⁻¹ * c) := by
    have he : B.filter (· ∈ D) = D := by
      ext x
      exact ⟨fun hx => (mem_filter.1 hx).2, fun hx => mem_filter.2 ⟨hDB hx, hx⟩⟩
    rw [show (∑ x ∈ B, clusterEnergy (openEdges a) D u x) =
        ∑ x ∈ D, clusterGradSq (openEdges a) D u x by
      have he' : (∑ x ∈ B.filter (· ∈ D), clusterGradSq (openEdges a) D u x) =
          ∑ x ∈ B, clusterEnergy (openEdges a) D u x := by rw [sum_filter]; rfl
      rwa [he, eq_comm] at he']
    rw [sum_clusterGradSq_eq_restricted_cubeForm_env (a := a) U u]
    refine ((cubeForm_le_inv_lam_mul_envForm a U _).trans
      (mul_le_mul_of_nonneg_left
        (envForm_le_card_mul_of_lipschitz_datum m u f hu huf hf) (inv_nonneg.2 hl.le))).trans ?_
    calc (lam : ℝ)⁻¹ * ((D.card : ℝ) * c) = (D.card : ℝ) * ((lam : ℝ)⁻¹ * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hDB)
        (mul_nonneg (inv_nonneg.2 hl.le) hc)
  have hBpos : 0 < (B.card : ℝ) := by dsimp [B]; rw [card_enl]; positivity
  have hle : c ≤ (lam : ℝ)⁻¹ * c := le_mul_of_one_le_left hc hℓ
  have he : 4 * (d : ℝ) * (lam : ℝ)⁻¹ * Λ ^ 2 = 4 * ((lam : ℝ)⁻¹ * c) := by dsimp [c]; ring
  rw [he]
  change avg B (fun x => 2 * (clusterEnergy (openEdges a) D u x + c)) ≤ 4 * ((lam : ℝ)⁻¹ * c)
  rw [avg, div_le_iff₀ hBpos, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  nlinarith only [hE', hle, hBpos]

/-- The enlarged cubes are nested only if their scales are (a copy of a private lemma of the unit
file `Dirichlet/DirichletMeyers.lean`). -/
theorem le_of_enl_subset_enl (hd : 0 < d) {k m : ℕ} {y z : Vertex d}
    (h : enl 1 k y ⊆ enl 1 m z) : k ≤ m := by
  have hCard : ((enl 1 k y).card : ℝ) ≤ (enl 1 m z).card := by exact_mod_cast card_le_card h
  rw [card_enl, ← pow_mul, card_enl, ← pow_mul] at hCard
  have hScale := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hCard
  exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_right hScale hd)

/-- Boundary Meyers with a mesoscopic cutoff, with conductances. The loss is a fixed power of the
cutoff side length, whose exponent is chosen independently of the sizes of the two cubes and of
the environment. -/
theorem exists_cubeGradNorm_le_of_dirichletMeyersBoxes_env (hd : 2 ≤ d)
    (lam : Set.Ioc (0 : ℝ) 1) {CG : ℝ} (hCG : 0 ≤ CG) :
    ∃ q C e : ℝ, 1 < q ∧ 0 ≤ C ∧ 0 < e ∧ ∃ k₀ : ℕ, ∀ (a : Environment d lam)
      (hP : PartitionEvent (openEdges a)) (n m : ℕ), n ≤ m → k₀ ≤ m →
      PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d) →
      DirichletMeyersBoxes CG (openEdges a) n m →
      ∀ (u f : Vertex d → ℝ) (Λ : ℝ), 0 ≤ Λ →
        (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val) ∈
          envCubeHarmonic a ⟨m, 0⟩ →
        (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val - f x.val) ∈
          envCubeZeroBoundary a ⟨m, 0⟩ →
        (∀ x ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
          ∀ y ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
          (openGraph (openEdges a)).Adj x y → |f x - f y| ≤ Λ) →
        cubeGradNorm (openEdges a) m (2 * q) u ≤ C * ((3 : ℝ) ^ n) ^ e * Λ := by
  have hd0 : 0 < d := by omega
  obtain ⟨A, hA, k₀, hRH⟩ := exists_envDirichlet_box_reverse_holder hd lam hCG
  obtain ⟨ε, hε, t, ht, η, hη, M, hM, hMe⟩ :=
    meyers_triadic_uniform_moment_rate (show 1 ≤ d by omega) hA
  let q := 1 + ε / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  let e := t * η * (1 / (2 * q))
  let C := M ^ (1 / (2 * q)) * √(4 * (d : ℝ) * (lam : ℝ)⁻¹)
  refine ⟨q, C, e, hq, by dsimp [C]; positivity, by dsimp [e]; positivity, k₀, ?_⟩
  intro a hP n m hnm hk₀m hU hBoxes u f Λ hΛ hu huf hf
  let D := crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d)
  let G (x : Vertex d) := 2 * (clusterEnergy (openEdges a) D u x + d * Λ ^ 2)
  have hG : ∀ x, 0 ≤ G x := fun x => mul_nonneg (by norm_num)
    (add_nonneg (clusterEnergy_nonneg _ _ _ _) (by positivity))
  let K : ℝ := ((3 : ℝ) ^ n) ^ t
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hLocal (k : ℕ) (y : Vertex d) (hnk : n ≤ k)
      (hSub : enl 1 k y ⊆ enl 1 m (0 : Vertex d)) :
      avg (cube k y) G ≤ A *
        avg (enl 1 k y) (fun x => G x ^ ((d : ℝ) / (d + 1))) ^ (((d : ℝ) + 1) / d) := by
    have hk := le_of_enl_subset_enl hd0 hSub
    have hy := hSub (cube_subset_enl 1 k y (mem_cube_self k y))
    apply hRH a hP ⟨m, 0⟩ hU hk₀m k y hk _ (hBoxes.2 k (mem_Icc.2 ⟨hnk, hk⟩) y hy)
      u f Λ hΛ hu huf hf
    exact fun z hz => (hBoxes.1 z (hSub hz)).trans hnk
  have hMeyers := hMe K hK m 0 G (fun _ => n) hG (fun _ _ _ => rfl)
    (fun _ _ _ => Nat.le_succ _) (fun z hz => (cube_mono hnm z).trans (cube_subset_enl_of_mem hz))
    hLocal
    (by dsimp [K]; rw [sum_const, nsmul_eq_mul]; exact (mul_comm _ _).le)
  have hℓ : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
  have hE := avg_augmented_envDirichlet_energy_le m u f hu huf hf
  have hN := cubeGradNorm_le_of_augmented_energy m u (show 0 ≤ (d : ℝ) * Λ ^ 2 by positivity)
    hq0 (mul_nonneg hM (Real.rpow_nonneg hK _)) hMeyers
    (mul_nonneg (mul_nonneg (by positivity) hℓ) (sq_nonneg Λ)) hE
  refine hN.trans_eq ?_
  dsimp only [K, e, C]
  rw [Real.mul_rpow hM (Real.rpow_nonneg hK _), ← Real.rpow_mul hK,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n),
    Real.sqrt_mul (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ)) hℓ), Real.sqrt_sq hΛ]
  ring_nf

end Rigidity.Conductance
