import PercolationClusterHomogenization.Proofs.Cluster.DirichletMeyersBoxes
import PercolationClusterHomogenization.Proofs.Cluster.DirichletReverseHolder
import PercolationClusterHomogenization.Proofs.Dirichlet.ClusterGradientNorm

/-!
# Boundary Meyers estimate with a mesoscopic cutoff
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim

variable {d : ℕ}

private theorem le_of_enl_subset_enl (hd : 0 < d) {k m : ℕ} {y z : Vertex d}
    (h : enl 1 k y ⊆ enl 1 m z) : k ≤ m := by
  have hCard : ((enl 1 k y).card : ℝ) ≤ (enl 1 m z).card := by exact_mod_cast card_le_card h
  rw [card_enl, ← pow_mul, card_enl, ← pow_mul] at hCard
  have hScale := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hCard
  exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_right hScale hd)

/-- Boundary Meyers with a mesoscopic cutoff. The loss is a fixed power of the cutoff
side length, whose exponent is chosen independently of the sizes of the two cubes. -/
theorem exists_cubeGradNorm_le_of_dirichletMeyersBoxes (hd : 2 ≤ d) {CG : ℝ} (hCG : 0 ≤ CG) :
    ∃ q C e : ℝ, 1 < q ∧ 0 ≤ C ∧ 0 < e ∧ ∃ k₀ : ℕ, ∀ (ω : Configuration d)
      (hP : PartitionEvent ω) (n m : ℕ), n ≤ m → k₀ ≤ m →
      PartitionResolved ω (⟨m, 0⟩ : TriadicCube d) → DirichletMeyersBoxes CG ω n m →
      ∀ (u f : Vertex d → ℝ) (Λ : ℝ), 0 ≤ Λ →
        (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val) ∈ cubeHarmonic ω ⟨m, 0⟩ →
        (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x.val - f x.val) ∈
          cubeZeroBoundary ω ⟨m, 0⟩ →
        (∀ x ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
          ∀ y ∈ crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d),
          (openGraph ω).Adj x y → |f x - f y| ≤ Λ) →
        cubeGradNorm ω m (2 * q) u ≤ C * ((3 : ℝ) ^ n) ^ e * Λ := by
  have hd0 : 0 < d := by omega
  obtain ⟨A, hA, k₀, hRH⟩ := exists_dirichlet_box_reverse_holder hd hCG
  obtain ⟨ε, hε, t, ht, η, hη, M, hM, hMe⟩ :=
    meyers_triadic_uniform_moment_rate (show 1 ≤ d by omega) hA
  let q := 1 + ε / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  let e := t * η * (1 / (2 * q))
  let C := M ^ (1 / (2 * q)) * √(4 * (d : ℝ))
  refine ⟨q, C, e, hq, by dsimp [C]; positivity, by dsimp [e]; positivity, k₀, ?_⟩
  intro ω hP n m hnm hk₀m hU hBoxes u f Λ hΛ hu huf hf
  let D := crossingClusterVertices ω (⟨m, 0⟩ : TriadicCube d)
  let G (x : Vertex d) := 2 * (clusterEnergy ω D u x + d * Λ ^ 2)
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
    apply hRH ω hP ⟨m, 0⟩ hU hk₀m k y hk _ (hBoxes.2 k (mem_Icc.2 ⟨hnk, hk⟩) y hy)
      u f Λ hΛ hu huf hf
    exact fun z hz => (hBoxes.1 z (hSub hz)).trans hnk
  have hMeyers := hMe K hK m 0 G (fun _ => n) hG (fun _ _ _ => rfl)
    (fun _ _ _ => Nat.le_succ _) (fun z hz => (cube_mono hnm z).trans (cube_subset_enl_of_mem hz)) hLocal
    (by dsimp [K]; rw [sum_const, nsmul_eq_mul]; exact (mul_comm _ _).le)
  have hE := avg_augmented_dirichlet_energy_le m u f hu huf hf
  have hN := cubeGradNorm_le_of_augmented_energy m u (show 0 ≤ (d : ℝ) * Λ ^ 2 by positivity)
    hq0 (mul_nonneg hM (Real.rpow_nonneg hK _)) hMeyers (by positivity) hE
  refine hN.trans_eq ?_
  dsimp only [K, e, C]
  rw [Real.mul_rpow hM (Real.rpow_nonneg hK _), ← Real.rpow_mul hK,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ)), Real.sqrt_sq hΛ]
  ring

end Rigidity.Dirichlet