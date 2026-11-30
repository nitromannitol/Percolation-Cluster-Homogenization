import PercolationClusterHomogenization.Proofs.Dirichlet.DirichletTriadicJump
import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallDirichletLift
import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumNorm
import PercolationClusterHomogenization.Proofs.Regularity.DirichletLiftsAS

/-!
# Local polynomial lifts on origin balls
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation MvPolynomial Rigidity.External Rigidity.Percolation
  Rigidity.Dirichlet Rigidity.Proofs.S2

variable {d : ℕ}

/-- Restricting the cube Dirichlet solutions to origin balls gives a uniform bound at every
large radius. The scale ratio controls both the normalization and the polynomial growth. -/
theorem exists_localBallPolynomialLifts_of_cubeLifts {J : ℕ} (hJ : 4 ≤ J)
    {κ δ : ℝ} (hκ : 0 < κ) (K : ℕ → ℝ) (hK : ∀ k, 0 < K k) :
    ∃ A : ℕ → ℝ, (∀ k, 0 < A k) ∧ ∀ {ω : Configuration d} (C : OpenComponent ω),
      0 < d → C.supp.Infinite → ∀ X : ℝ, 1 ≤ X →
      (∀ r : ℝ, X ≤ r → κ * r ^ d ≤ (componentEuclideanBall C 0 r).card) →
      (∀ n : ℕ, 1 ≤ n → X ≤ (3 : ℝ) ^ (J * n) →
        let m := J * n
        let U : TriadicCube d := ⟨m, 0⟩
        PartitionSizeLe ω U n ∧
        ∀ (k : ℕ) (f : MvPolynomial (Fin d) ℝ), f.IsHomogeneous k →
          polynomialLaplacian f = 0 →
          ∃ v : CubeFun ω U, v ∈ cubeHarmonic ω U ∧
            clusterCubeL2 ω m
              (fun x => cubeExtend ω U v x - eval (fun i => (x i : ℝ)) f) ≤
              K k * (1 + ‖continuumScaledCoefficients k f 1‖) *
                ((3 : ℝ) ^ m) ^ ((k : ℝ) - δ)) →
      ∀ (k : ℕ) (f : MvPolynomial (Fin d) ℝ), f.IsHomogeneous k →
        polynomialLaplacian f = 0 → ∀ r : ℝ, X ≤ r →
        ∃ v : C → ℝ, IsHarmonicInBall C r v ∧
          componentBallL2 C 0 r (v - restrictContinuumPolynomial C f) ≤
            A k * (1 + ‖continuumScaledCoefficients k f 1‖) * r ^ ((k : ℝ) - δ) := by
  let G : ℝ := 27 * (3 : ℝ) ^ J
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hG₀ := one_pos.trans_le hG
  let A (k : ℕ) := √(G ^ d / κ) * K k * max 1 (G ^ ((k : ℝ) - δ))
  have hA (k : ℕ) : 0 < A k := by
    dsimp only [A]
    exact mul_pos (mul_pos (Real.sqrt_pos.2 (by positivity)) (hK k))
      (one_pos.trans_le (le_max_left _ _))
  refine ⟨A, hA, ?_⟩
  intro ω C hd hinf X hX hCard hLifts k f hf hLap r hr
  have hr₀ := one_pos.trans_le (hX.trans hr)
  obtain ⟨n, hn, hLo, hHi⟩ := exists_triadic_scale_mul_between (show 0 < J by omega) (hX.trans hr)
  let j := J * n - 3
  have hJmul : 4 * n ≤ J * n := Nat.mul_le_mul_right n hJ
  have hj : j + 3 = J * n := by dsimp [j]; omega
  have hnj : n ≤ j := by dsimp [j]; omega
  let R : ℝ := (3 : ℝ) ^ (j + 3)
  have hLo' : 27 * r ≤ R := by simpa only [R, hj] using hLo
  have hHi' : R < G * r := by simpa only [R, hj, G] using hHi
  have hrR : r ≤ R := (by linarith : r ≤ 27 * r).trans hLo'
  have hR₀ := hr₀.trans_le hrR
  have hrj : r ≤ (3 : ℝ) ^ j := by
    unfold R at hLo'
    rw [pow_add, show (3 : ℝ) ^ 3 = 27 by norm_num] at hLo'
    linarith
  have hDir := hLifts n hn (by simpa only [R, hj] using hr.trans hrR)
  dsimp only at hDir
  rw [← hj] at hDir
  obtain ⟨hSize, hDir⟩ := hDir
  obtain ⟨v, hv, hErr⟩ := hDir k f hf hLap
  have hsc : ∀ x ∈ triadicCubeFinset d (j + 3) 0, (partitionCube ω x).scale ≤ j := fun x hx =>
    (hSize.2 x (mem_cubeFinset_iff_vertices.1 hx)).trans hnj
  let w : C → ℝ := fun x => cubeExtend ω ⟨j + 3, 0⟩ v x.val
  have hw := cubeExtend_isHarmonicInBall hd hSize.1 C hinf hsc hrj hv
  refine ⟨w, hw, ?_⟩
  let a := (k : ℝ) - δ
  have hRatio : R / r ≤ G := (div_le_iff₀ hr₀).2 hHi'.le
  have hSqrt : √((R / r) ^ d / κ) ≤ √(G ^ d / κ) := Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hR₀.le hr₀.le) hRatio d) hκ.le)
  have hRate : R ^ a ≤ max 1 (G ^ a) * r ^ a := by
    by_cases ha : 0 ≤ a
    · refine (Real.rpow_le_rpow hR₀.le hHi'.le ha).trans ?_
      rw [Real.mul_rpow hG₀.le hr₀.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr₀.le _)
    · exact (Real.rpow_le_rpow_of_nonpos hr₀ hrR (le_of_not_ge ha)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hr₀.le _) (le_max_left _ _))
  have he := componentBallL2_cubeExtend_sub_le hd hSize.1 C hinf hsc hr₀ hrj hκ (hCard r hr)
    v (fun x => eval (fun i => (x i : ℝ)) f)
  have hKN : 0 ≤ K k * (1 + ‖continuumScaledCoefficients k f 1‖) :=
    mul_nonneg (hK k).le (by positivity)
  calc
    _ ≤ √((R / r) ^ d / κ) * clusterCubeL2 ω (j + 3)
        (fun x => cubeExtend ω ⟨j + 3, 0⟩ v x - eval (fun i => (x i : ℝ)) f) := he
    _ ≤ √(G ^ d / κ) * (K k * (1 + ‖continuumScaledCoefficients k f 1‖) * R ^ a) :=
      mul_le_mul hSqrt hErr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ √(G ^ d / κ) * (K k * (1 + ‖continuumScaledCoefficients k f 1‖) *
        (max 1 (G ^ a) * r ^ a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRate hKN) (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [A, a]; ring

end Rigidity.Proofs.Regularity
