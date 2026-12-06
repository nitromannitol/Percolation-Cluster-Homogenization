import PercolationClusterHomogenization.Proofs.Conductance.DirichletBoundaryRateEnv
import PercolationClusterHomogenization.Proofs.Conductance.DirichletBoundedEnv
import PercolationClusterHomogenization.Proofs.Conductance.DirichletLipschitzEnv
import PercolationClusterHomogenization.Proofs.Regularity.LocalDirichletPolynomialLift

/-!
# Lifting a homogeneous polynomial to a crossing cube, with conductances

The weighted version of `Proofs/Regularity/LocalDirichletPolynomialLift.lean` for conductances in
`{0} ∪ [λ, 1]`. The Dirichlet solution `v ∈ envCubeHarmonic a ⟨m, 0⟩` with the boundary values of
the lattice Newton sum `f` of a homogeneous harmonic polynomial is bounded and has Dirichlet energy
at most `d Λ² |□_m|` (`envForm_le_of_lipschitz_datum`), so the boundary error is that of
`envCubeBoundaryError_le_of_lipschitz_energy`, whose constant has `d λ⁻¹` in place of `d` in its
last term. The constant `K` depends on `d` and `k` only; the factor `K` multiplies
`CH * CM + 1 + √P` with `P = 2 (d² + 1) (2 d² + 8 3^d d² e + d λ⁻¹)`, the unit `P` with `λ⁻¹` in the
last term. The proof is that of the unit file.
-/

namespace Rigidity.Conductance

open Finset LatticeProb LatticeHC LatticeProb.Percolation MvPolynomial
  Rigidity.Percolation Rigidity.External Rigidity.Dirichlet Rigidity.Proofs.Regularity
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Bounds for the gradient and homogenization error of the Dirichlet solution imply
a local harmonic lift of a homogeneous polynomial on the crossing cluster. -/
theorem exists_envCube_harmonic_lift_of_dirichlet_bounds (hd : 0 < d)
    (lam : Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : Environment d lam} {m n : ℕ} (hm : 1 ≤ m)
      (hP : PartitionEvent (openEdges a))
      (hU : PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d))
      (hSize : PartitionSizeLe (openEdges a) ⟨m, 0⟩ n)
      {σ q CH CM α e δ : ℝ}, 0 < σ → 0 ≤ CH → 0 ≤ CM →
      ((3 : ℝ) ^ n) ^ (2 * d + 1) ≤ (3 : ℝ) ^ m →
      ((3 : ℝ) ^ n) ^ e * ((3 : ℝ) ^ m) ^ (-α) ≤ ((3 : ℝ) ^ m) ^ (-δ) →
      ((3 : ℝ) ^ n)⁻¹ ≤ (((3 : ℝ) ^ m) ^ (-δ)) ^ 2 →
      ((3 : ℝ) ^ m)⁻¹ ≤ ((3 : ℝ) ^ m) ^ (-δ) →
      (∀ u f : Vertex d → ℝ, ∀ Λ : ℝ, 0 ≤ Λ →
        (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val) ∈
          envCubeHarmonic a ⟨m, 0⟩ →
        (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val - f x.val) ∈
          envCubeZeroBoundary a ⟨m, 0⟩ →
        (∀ x ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
          ∀ y ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
            (openGraph (openEdges a)).Adj x y → |f x - f y| ≤ Λ) →
        cubeGradNorm (openEdges a) m (2 * q) u ≤ CM * ((3 : ℝ) ^ n) ^ e * Λ) →
      (∀ v : CubeFun (openEdges a) (⟨m, 0⟩ : TriadicCube d), v ∈ envCubeHarmonic a ⟨m, 0⟩ →
        let u := cubeExtend (openEdges a) ⟨m, 0⟩ v
        let vHom := dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd hP m hU u)
        clusterCubeL2 (openEdges a) m (u - vHom) ≤
          CH * ((3 : ℝ) ^ m) ^ (1 - α) * cubeGradNorm (openEdges a) m (2 * q) u) →
      ∀ p : MvPolynomial (Fin d) ℝ, p.IsHomogeneous k → polynomialLaplacian p = 0 →
        ∃ v : CubeFun (openEdges a) (⟨m, 0⟩ : TriadicCube d), v ∈ envCubeHarmonic a ⟨m, 0⟩ ∧
          clusterCubeL2 (openEdges a) m
            (fun x => cubeExtend (openEdges a) ⟨m, 0⟩ v x - eval (fun i => (x i : ℝ)) p) ≤
            K * (CH * CM + 1 + √(2 * ((d : ℝ) ^ 2 + 1) *
              (2 * (d : ℝ) ^ 2 + 8 * 3 ^ d * (d : ℝ) ^ 2 * Real.exp 1 + d * (lam : ℝ)⁻¹))) *
              (1 + ‖continuumScaledCoefficients k p 1‖) * ((3 : ℝ) ^ m) ^ ((k : ℝ) - δ) := by
  obtain ⟨B, hB, hData⟩ := exists_latticeNewtonSum_polynomial_data d k
  let K := 1 + 2 * B
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro a m n hm hP hU hSize σ q CH CM α e δ hσ hCH hCM hSizePow hMeyDecay hBdyDecay hInvDecay
    hGrad hHom p hp hLap
  let U : TriadicCube d := ⟨m, 0⟩
  let R : ℝ := (3 : ℝ) ^ m
  let S : ℝ := (3 : ℝ) ^ n
  let D := crossingClusterVertices (openEdges a) U
  let f := latticeNewtonSum k (polynomialFactorialCoefficients p)
  let g : Vertex d → ℝ := fun x => eval (fun i => (x i : ℝ)) p
  let na := ‖continuumScaledCoefficients k p 1‖
  let M := K * (1 + na) * R ^ k
  let Λ := M / R
  let β := 2 * (d : ℝ) ^ 2 + 8 * 3 ^ d * (d : ℝ) ^ 2 * Real.exp 1 + d * (lam : ℝ)⁻¹
  let P := 2 * ((d : ℝ) ^ 2 + 1) * β
  let r := R ^ (-δ)
  have hR₁ : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hS : 0 < S := by dsimp [S]; positivity
  have ha : 0 ≤ na := norm_nonneg _
  have hM : 0 < M := by dsimp [M]; positivity
  have hΛ : 0 < Λ := div_pos hM hR
  have hlam : (0 : ℝ) < lam := lam.2.1
  have hP' : 0 ≤ P := by dsimp [P, β]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hR.le _
  have hdeg : p.totalDegree ≤ k := by
    by_cases h : p = 0
    · simp [h]
    · exact (hp.totalDegree h).le
  obtain ⟨hBound, hBasis, hLipschitz⟩ := hData p hdeg R hR₁
  have hCoeff : ‖fun i : Fin d → Fin (k + 1) =>
      coeff (tensorIndexExponent i) p * ∏ j, R ^ (i j : ℕ)‖ = R ^ k * na := by
    change ‖continuumScaledCoefficients k p R‖ = _
    rw [continuumScaledCoefficients_eq_smul_of_isHomogeneous k p hp R, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ R ^ k)]
  have hBox {x : Vertex d} (hx : x ∈ U.vertices) (i : Fin d) : |(x i : ℝ)| ≤ R := by
    have hi := (mem_triadicCube_zero_iff'.1 hx) i
    have hi' : 2 * |(x i : ℝ)| < R := by
      dsimp [R]
      exact_mod_cast hi
    linarith
  have hFBound (x : Vertex d) (hx : x ∈ U.vertices) : |f x| ≤ M := by
    have h := hBound x (hBox hx)
    rw [hCoeff] at h
    exact h.trans (by dsimp only [K, M]; nlinarith only [mul_nonneg hK.le (pow_nonneg hR.le k)])
  have hSlope : B / R * (R ^ k * na) ≤ Λ := by
    dsimp only [Λ]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hR.le
    change B * (R ^ k * na) ≤ K * (1 + na) * R ^ k
    calc
      _ ≤ K * (R ^ k * na) := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith)
        (mul_nonneg (pow_nonneg hR.le _) ha)
      _ ≤ K * (R ^ k * (1 + na)) := by gcongr; linarith
      _ = _ := by ring
  have hLip (x y : Vertex d) (hx : x ∈ U.vertices) (hy : y ∈ U.vertices) :
      |f x - f y| ≤ Λ * ∑ i, |(x i : ℝ) - (y i : ℝ)| := by
    have h := hLipschitz x y (hBox hx) (hBox hy)
    rw [hCoeff] at h
    exact h.trans (mul_le_mul_of_nonneg_right hSlope (sum_nonneg fun _ _ => abs_nonneg _))
  have hIn {x : Vertex d} (hx : x ∈ D) : x ∈ U.vertices :=
    U.crossingCluster_subset (openEdges a) (mem_crossingClusterVertices.1 hx)
  have hOpenLip (x : Vertex d) (hx : x ∈ D) (y : Vertex d) (hy : y ∈ D)
      (hxy : (openGraph (openEdges a)).Adj x y) : |f x - f y| ≤ Λ := by
    have hℓ₁ : ∑ i, |(x i : ℝ) - (y i : ℝ)| = 1 := by
      exact_mod_cast (lattice_adj_iff_l1Dist.1 (openGraph_le (openEdges a) hxy))
    simpa only [hℓ₁, mul_one] using hLip x y (hIn hx) (hIn hy)
  obtain ⟨v, hv, hvf, hTrunc⟩ := exists_envCubeHarmonic_eq_on_boundary_bounded
    (fun x : ↥D => f x.val) (r := -M) (s := M) (by linarith)
    (fun x _ => abs_le.1 (hFBound x.val (hIn x.2)))
  let u := cubeExtend (openEdges a) U v
  let uHom := dirichletSolution (constCond fun _ => σ)
    (cubeInterior U.toIntegerCube) (cubeDatum hd hP m hU u)
  have huEq : (fun x : ↥D => u x.val) = v := by
    funext x
    exact cubeExtend_apply_of_mem v x.2
  have hu : (fun x : ↥D => u x.val) ∈ envCubeHarmonic a U := huEq.symm ▸ hv
  have huf : (fun x : ↥D => u x.val - f x.val) ∈ envCubeZeroBoundary a U := by
    change (fun x : ↥D => u x.val) - (fun x : ↥D => f x.val) ∈ envCubeZeroBoundary a U
    rwa [huEq]
  have hTrace (x : ↥D) (hx : ¬ U.IsLatticeInterior x.val) : v x = f x.val :=
    sub_eq_zero.mp (hvf x hx)
  have hBoundV (x : ↥D) : |v x| ≤ M := abs_le.2 (hTrunc x)
  have hQsize : 3 ≤ U.toIntegerCube.size := by
    change 3 ≤ 3 ^ m
    simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 3) hm
  have hForm := envForm_le_of_lipschitz_datum m u f hu huf hOpenLip
  rw [huEq] at hForm
  have hBdy := sum_sq_dirichletSolution_sub_le_boundaryError hd hP m hQsize hU f v
    hΛ.le hM.le hσ hBoundV (fun x hx => hFBound x ((U.mem_toIntegerCube_vertices x).1 hx))
    hTrace hLip (fun x _ => condLaplacian_latticeNewtonSum_eq_zero k p hdeg hLap x)
  have hBdy' :
      ∑ x ∈ U.toIntegerCube.vertices, (uHom x - f x) ^ 2 ≤ R ^ d * (√P * M * r) ^ 2 := by
    have he := envCubeBoundaryError_le_of_lipschitz_energy hd hP hU hSize hSizePow v hΛ hForm
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * M))
      (by positivity : 0 ≤ ((d : ℝ) ^ 2 + 1) * R)
    have hSizeEq := U.cast_size_toIntegerCube
    change (U.toIntegerCube.size : ℝ) = R at hSizeEq
    rw [hSizeEq] at hBdy
    have hh : ∑ x ∈ U.toIntegerCube.vertices, (uHom x - f x) ^ 2 ≤ P * M ^ 2 * R ^ d / S := by
      refine (hBdy.trans hb).trans_eq ?_
      dsimp only [Λ, P, β]
      field_simp [hR.ne', hS.ne']
      ring
    have hSmall : S⁻¹ ≤ r ^ 2 := hBdyDecay
    calc
      _ ≤ P * M ^ 2 * R ^ d / S := hh
      _ ≤ (P * M ^ 2 * R ^ d) * r ^ 2 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = R ^ d * ((√P) ^ 2 * M ^ 2 * r ^ 2) := by rw [Real.sq_sqrt hP']; ring
      _ = _ := by ring
  have hGradBound := hGrad u f Λ hΛ.le hu huf hOpenLip
  have hHom' : clusterCubeL2 (openEdges a) m (u - uHom) ≤ CH * CM * M * r := by
    calc
      _ ≤ CH * R ^ (1 - α) * cubeGradNorm (openEdges a) m (2 * q) u := hHom v hv
      _ ≤ CH * R ^ (1 - α) * (CM * S ^ e * Λ) :=
        mul_le_mul_of_nonneg_left hGradBound (by positivity)
      _ = CH * CM * M * (S ^ e * R ^ (-α)) := by
        rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]
        dsimp only [Λ]
        field_simp [hR.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hMeyDecay (by positivity)
  have hBasis' (x : Vertex d) (hx : x ∈ D) : |f x - g x| ≤ M * r := by
    have h := hBasis x (hBox (hIn hx))
    rw [hCoeff] at h
    refine (h.trans hSlope).trans ?_
    rw [show Λ = M * R⁻¹ by dsimp [Λ]; ring]
    exact mul_le_mul_of_nonneg_left hInvDecay hM.le
  refine ⟨v, hv, ?_⟩
  change clusterCubeL2 (openEdges a) m (u - g) ≤
    K * (CH * CM + 1 + √P) * (1 + na) * R ^ ((k : ℝ) - δ)
  refine (clusterCubeL2_sub_le_of_dirichlet_errors m u uHom f g
    (by positivity : 0 ≤ √P * M * r) (by positivity : 0 ≤ M * r) hHom' hBdy' hBasis').trans_eq ?_
  dsimp only [M, r]
  rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_natCast]
  ring

end Rigidity.Conductance
