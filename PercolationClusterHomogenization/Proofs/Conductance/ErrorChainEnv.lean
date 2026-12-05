import PercolationClusterHomogenization.Proofs.Conductance.TileSumsEnv
import PercolationClusterHomogenization.Proofs.Conductance.PropSixOneEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralErrorChain

/-!
# The error chain of Section 6 in every dimension, with conductances

Lemmas 6.2 and 6.3 and Proposition 6.1 of Armstrong and Dario combined, in every dimension
`d ≥ 2`, for an environment `a` with conductances in `{0} ∪ [λ, 1]` (`envCube_error_chain`). The
scales and the homogenized conductance `σ` are explicit and nothing is chosen inside: the
constants `K₀` (Poincaré constant of the partition cells), `C₃` and `C_A` are the lattice
constants of the unit file `Dirichlet/GeneralErrorChain.lean`, independent of `a` and of `λ`.
For `u` harmonic for `−∇·a∇` on `C_*(□_m)` at the vertices whose lattice neighbours lie in
`□_m`, and `u_h` the homogenized solution,
`Σ_{C_*(□_m)} (u − u_h)² ≤ 2 P (δ₁ + δ₂) / λ + 2 δ₃`.

The changes with respect to the unit statement are the two factors `λ⁻¹` of the weights:
the division by `λ` of Proposition 6.1 (`envCube_sum_sq_sub_uhom_le_of_poincare`), and the
constant `4` in the `L²` distance of the patch to the affine approximations, which becomes
`4 λ⁻¹` (`sum_sq_envCubeTilePatch_tiles_le_of_poincare`), in `δ₂` and `δ₃`
(`envChainDeltaTwoWithPoincare`, `envChainDeltaThreeWithPoincare`). The error `δ₁` and the
Poincaré constants `cubeChainP`, `cubeChainPT` of the unit file are reused.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ}

/-- The error `δ₂` of Lemma 6.3 in the error chain. -/
noncomputable def envChainDeltaTwoWithPoincare (d : ℕ) (σ l ε γ t PT CA : ℝ) (m k k₀ : ℕ)
    (S2 St : ℝ) : ℝ :=
  (6 * ((3 ^ k : ℕ) : ℝ) ^ d * ((ε + d * (3 ^ (k₀ + 1) + 1) / ((3 ^ k : ℕ) : ℝ)) *
      (S2 / ((3 ^ k : ℕ) : ℝ) ^ d)) +
    3 * (max σ 1 * ((d : ℝ) * (3 * ((1 + (d : ℝ)) * 2 ^ d * ((3 ^ k : ℕ) : ℝ) ^ 3 *
      (10 * (d : ℝ) * max σ 1 / (σ * (((3 ^ (4 * k) : ℕ) : ℝ)) ^ 2)) +
        1 / ((3 ^ k : ℕ) : ℝ)) * S2))) +
    6 * max σ 1 * ((d : ℝ) * (1 / ((3 ^ (3 * k) : ℕ) : ℝ)) ^ 2) *
      (PT * (4 * l⁻¹ * S2) +
        CA * ((3 ^ k : ℕ) : ℝ) ^ 4 / (((3 ^ (4 * k) : ℕ) : ℝ)) ^ 2 * S2)) +
  ((3 ^ m : ℕ) : ℝ) ^ d *
    ((2 + 3 * max σ 1 / σ) *
      (2 * (σ * ((2 * d * ((3 ^ (4 * k) + 3 + 3 * 3 ^ k + 3 ^ (3 * k) + 3 ^ k + 1 : ℕ) : ℝ) /
          ((3 ^ m : ℕ) : ℝ)) ^ (1 - 2 / t) *
        ((d : ℝ) ^ (t / 2 - 1) * (St / ((3 ^ m : ℕ) : ℝ) ^ d)) ^ (2 / t))) +
        88 * max σ 1 * Real.exp (γ + 4 * γ ^ 2) *
          ((2 * (d : ℝ)) ^ (t / (t - 2)) / (1 - γ * (t / (t - 2)))) ^ (1 - 2 / t) *
          ((((3 ^ (4 * k) + 3 + 3 * 3 ^ k + 3 ^ (3 * k) + 3 ^ k : ℕ) : ℝ) + 1) /
            ((3 ^ m : ℕ) : ℝ)) ^ γ *
          ((d : ℝ) ^ (t / 2 - 1) * (St / ((3 ^ m : ℕ) : ℝ) ^ d)) ^ (2 / t)))

/-- The `L²` error `δ₃` of Lemma 6.3 (iii) in the error chain. -/
noncomputable def envChainDeltaThreeWithPoincare (σ l PT C₃ : ℝ) (k : ℕ) (S2 : ℝ) : ℝ :=
  2 * (PT * (4 * l⁻¹ * S2)) +
    2 * (C₃ * ((3 ^ k : ℕ) : ℝ) ^ 4 / (((3 ^ (4 * k) : ℕ) : ℝ)) ^ 2 * (σ / σ * S2))

/-- The error `δ₂` with the Poincaré constant from the partition-cell sizes. -/
noncomputable def envChainDeltaTwo (d : ℕ) (σ l ε γ t K₀ CA : ℝ) (m k k₀ : ℕ) (S2 St : ℝ) : ℝ :=
  envChainDeltaTwoWithPoincare d σ l ε γ t (cubeChainPT d K₀ k k₀) CA m k k₀ S2 St

/-- The error `δ₃` with the Poincaré constant from the partition-cell sizes. -/
noncomputable def envChainDeltaThree (d : ℕ) (σ l K₀ C₃ : ℝ) (k k₀ : ℕ) (S2 : ℝ) : ℝ :=
  envChainDeltaThreeWithPoincare σ l (cubeChainPT d K₀ k k₀) C₃ k S2

/-- **The error chain of Section 6** in every dimension `d ≥ 2`. -/
theorem envCube_error_chain_of_poincare (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) {σ : ℝ}
    (hσ : 0 < σ) :
    ∃ C₃ CA : ℝ, 0 ≤ C₃ ∧ 0 ≤ CA ∧
    ∀ (a : Environment d lam) (hP : PartitionEvent (openEdges a)) (m k k₀ : ℕ), k₀ ≤ k →
      2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ 3 ^ m →
      (∀ x ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices, (partitionCube (openEdges a) x).scale ≤ k₀) →
      ∀ (P PT : ℝ), 0 ≤ P → 0 ≤ PT →
      (∀ f : Vertex d → ℝ,
        (∀ x, ¬(x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩ ∧
          (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x) → f x = 0) →
        ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, f x ^ 2 ≤
          P * ∑ z ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩ ∧
              (openGraph (openEdges a)).Adj z (z + unit j) then
                (f (z + unit j) - f z) ^ 2 else 0)) →
      (∀ T : TriadicCube d, T.scale = k →
        T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → ∀ f : Vertex d → ℝ,
        (∀ x, ¬(x ∈ crossingClusterVertices (openEdges a) T ∧ T.IsLatticeInterior x) → f x = 0) →
        ∑ x ∈ crossingClusterVertices (openEdges a) T, f x ^ 2 ≤
          PT * ∑ z ∈ crossingClusterVertices (openEdges a) T, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices (openEdges a) T ∧
              (openGraph (openEdges a)).Adj z (z + unit j) then
              (f (z + unit j) - f z) ^ 2 else 0)) →
      ∀ (hU : PartitionResolved (openEdges a) ⟨m, 0⟩) {ε : ℝ}, 0 ≤ ε →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ q : Fin d → ℝ, |(∑ j, q j ^ 2 / σ) / 2 + envCubeMu a T q| ≤ ε * ∑ j, q j ^ 2) →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ ξ : Fin d → ℝ, |envCubeNu a T ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤ ε * ∑ j, ξ j ^ 2) →
      ∀ {γ t : ℝ}, 0 < γ → γ ≤ 1 / 16 → 2 < t → γ * (t / (t - 2)) < 1 →
      ∀ u : Vertex d → ℝ,
      (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x) ∈ envCubeHarmonic a ⟨m, 0⟩ →
      ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
        (u x - dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
          (cubeDatum (by omega) hP m hU u) x) ^ 2 ≤
        2 * (P *
          ((cubeChainDeltaOne d σ ε t m k
              (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u))
              (innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u) t) +
            envChainDeltaTwoWithPoincare d σ (lam : ℝ) ε γ t PT CA m k k₀
              (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u))
              (innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u) t)) / (lam : ℝ))) +
        2 * envChainDeltaThreeWithPoincare σ (lam : ℝ) PT C₃ k
          (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
            (cubeDatum (by omega) hP m hU u)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₃, hC₃, h3⟩ := exists_sum_sq_patch_sub_le_inner (d := d) hd0 (fun _ => σ)
    hσ (fun _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨CA, hCA, hA⟩ := cube_exists_sum_tiles_sq_dirichletSolution_sub_le hd0 hσ
  refine ⟨C₃, CA, hC₃, hCA, ?_⟩
  intro a hP m k k₀ hk₀k hbig hk₀ P PT hP0 hPT hPoincare hPoincareT hU ε hε0 hμ hν γ t hγ0 hγ ht hγt
    u hu
  set w := cubeDatum hd0 hP m hU u with hw
  obtain ⟨hsub, hT1, hT2⟩ := blockGeometry (d := d) (m := m) (k := k) (r := 3 ^ (4 * k)) hbig
  have hdiv := blockCorner_dvd (d := d) m k (3 ^ (4 * k))
  have hkm : k + 1 ≤ m := by
    have h : 3 ^ (k + 1) ≤ 3 ^ m := by rw [pow_succ]; omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h
  have hkU : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube (openEdges a) x).scale ≤ k₀ :=
    fun x hx => hk₀ x (origin_vertices_subset_succ' m hx)
  have hkUk : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube (openEdges a) x).scale ≤ k :=
    fun x hx => (hkU x hx).trans hk₀k
  have hsz : (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size = 3 ^ m := rfl
  have hV : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) ^ d := by
    have : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos (by norm_num : 0 < 3) m
    exact pow_pos this d
  have h62 := envCube_lemmaSixTwo (n := 2 * k) (r := 3 ^ (4 * k)) hd0 hP (by omega) (by omega)
    (by positivity) hU hkUk hσ hε0 hμ hu ht.le
  rw [hsz] at h62
  have h₁ : innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) ≤
      innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube u +
        cubeChainDeltaOne d σ ε t m k
          (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube w)
          (innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube w t) := by
    refine (le_add_mul_of_div_le hV h62).trans_eq ?_
    simp only [cubeChainDeltaOne, innerSqSum, innerRpowSum]
    ring
  have h63 := envCube_lemmaSixThree (ρ := 3 ^ (3 * k)) hd0 hP hkUk hσ w
    (by positivity) hdiv (blockCount m k (3 ^ (4 * k))) hsub hT1 hT2 (by positivity) hγ0 hγ ht hγt
  rw [hsz] at h63
  have h63' := le_add_add_mul_of_div_le hV h63
  have hS2uh := innerSqSum_dirichletSolution_le hd0 hσ (⟨m, 0⟩ : TriadicCube d).toIntegerCube w
  have h4 : (0 : ℝ) ≤ 4 * (lam : ℝ)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 lam.2.1.le)
  have htile := envCube_sum_tileError_le hd0 hP hk₀k hU hkU hε0 hν hdiv
    (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) hsub
  have hpatch := sum_sq_envCubeTilePatch_tiles_le_of_poincare hd0 hPT hP hk₀k hkU hPoincareT hdiv
    (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) hsub
  have haff := hA (⟨m, 0⟩ : TriadicCube d).toIntegerCube w (3 ^ (4 * k))
    (by positivity) (blockCorner m k (3 ^ (4 * k))) (blockCount m k (3 ^ (4 * k))) (3 ^ k)
    (by positivity) hsub
  have hlay := cube_layer_energy_div_le (⟨m, 0⟩ : TriadicCube d).toIntegerCube
    (by rw [hsz]; positivity) w hσ.le
    (3 ^ (4 * k) + 3 + 3 * 3 ^ k + 3 ^ (3 * k) + 3 ^ k + 1) ht.le
  have hhardy := cube_hardy_term_le (⟨m, 0⟩ : TriadicCube d).toIntegerCube w ht.le
  rw [hsz] at hlay hhardy
  have hγt' : 0 < 1 - γ * (t / (t - 2)) := by linarith
  have h₂ : innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (patch (cubeCutoff (cornerCube (blockCorner m k (3 ^ (4 * k)))
            (blockCount m k (3 ^ (4 * k)) * 3 ^ k)) (3 ^ (3 * k)))
          (envCubeTilePatch a k (blockCorner m k (3 ^ (4 * k)))
            (dirichletSolution (constCond fun _ => σ)
              (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w))
          (dirichletSolution (constCond fun _ => σ)
            (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w)) ≤
      innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) +
        envChainDeltaTwoWithPoincare d σ (lam : ℝ) ε γ t PT CA m k k₀
          (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube w)
          (innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube w t) := by
    refine h63'.trans (add_le_add le_rfl ?_)
    unfold envChainDeltaTwoWithPoincare
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hV.le)
    · refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_left (htile.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hS2uh (by positivity)) (by positivity))) (by positivity)
      · gcongr
        exact hS2uh
      · refine mul_le_mul_of_nonneg_left (add_le_add ?_ haff) (by positivity)
        exact hpatch.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS2uh h4) hPT)
    · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlay (by norm_num))
        (mul_le_mul_of_nonneg_left hhardy ?_)) (by positivity)
      have h1 : 0 ≤ ((2 * (d : ℝ)) ^ (t / (t - 2)) / (1 - γ * (t / (t - 2)))) ^ (1 - 2 / t) :=
        Real.rpow_nonneg (div_nonneg (by positivity) hγt'.le) _
      positivity
  have h3' := h3 (⟨m, 0⟩ : TriadicCube d).toIntegerCube w (3 ^ (4 * k))
    (by positivity) (blockCorner m k (3 ^ (4 * k))) (blockCount m k (3 ^ (4 * k))) (3 ^ k)
    (by positivity) hsub (3 ^ (3 * k)) (crossingClusterVertices (openEdges a) ⟨m, 0⟩)
    (Finset.filter_subset _ _)
    (envCubeTilePatch a k (blockCorner m k (3 ^ (4 * k))) (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w))
  have h₃ := h3'.trans (show _ ≤ envChainDeltaThreeWithPoincare σ (lam : ℝ) PT C₃ k
      (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube w) by
    unfold envChainDeltaThreeWithPoincare
    exact add_le_add (mul_le_mul_of_nonneg_left (hpatch.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS2uh h4) hPT))
      (by norm_num)) le_rfl)
  have hv : ∀ x, x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube →
      patch (cubeCutoff (cornerCube (blockCorner m k (3 ^ (4 * k)))
          (blockCount m k (3 ^ (4 * k)) * 3 ^ k)) (3 ^ (3 * k)))
        (envCubeTilePatch a k (blockCorner m k (3 ^ (4 * k)))
          (dirichletSolution (constCond fun _ => σ)
            (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w))
        (dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) x =
      dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w x := by
    intro x hx
    refine patch_cubeCutoff_of_not_mem _ _ _ _ fun hxT => hx ?_
    refine shrinkCube_one_vertices_subset_cubeInterior _ (shrinkCube_vertices_mono _
      (show 1 ≤ 3 ^ (4 * k) + 3 from le_trans (by norm_num) (Nat.le_add_left 3 _))
      (hsub (cornerCube_mul_subset_succ _ _ _ hxT)))
  exact envCube_sum_sq_sub_uhom_le_of_poincare hd0 hP0 hP hPoincare hU hu hv h₁ h₂ h₃
/-- The error chain with the Poincaré constants from the partition-cell sizes. -/
theorem envCube_error_chain (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ K₀ C₃ CA : ℝ, 0 ≤ K₀ ∧ 0 ≤ C₃ ∧ 0 ≤ CA ∧
    ∀ (a : Environment d lam) (hP : PartitionEvent (openEdges a)) (m k k₀ : ℕ), k₀ ≤ k →
      2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ 3 ^ m →
      (∀ x ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices, (partitionCube (openEdges a) x).scale ≤ k₀) →
      ∀ (hU : PartitionResolved (openEdges a) ⟨m, 0⟩) {ε : ℝ}, 0 ≤ ε →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ q : Fin d → ℝ, |(∑ j, q j ^ 2 / σ) / 2 + envCubeMu a T q| ≤ ε * ∑ j, q j ^ 2) →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ ξ : Fin d → ℝ, |envCubeNu a T ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤ ε * ∑ j, ξ j ^ 2) →
      ∀ {γ t : ℝ}, 0 < γ → γ ≤ 1 / 16 → 2 < t → γ * (t / (t - 2)) < 1 →
      ∀ u : Vertex d → ℝ,
      (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x) ∈ envCubeHarmonic a ⟨m, 0⟩ →
      ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
        (u x - dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
          (cubeDatum (by omega) hP m hU u) x) ^ 2 ≤
        2 * (cubeChainP d K₀ m k₀ *
          ((cubeChainDeltaOne d σ ε t m k
              (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u))
              (innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u) t) +
            envChainDeltaTwo d σ (lam : ℝ) ε γ t K₀ CA m k k₀
              (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u))
              (innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                (cubeDatum (by omega) hP m hU u) t)) / (lam : ℝ))) +
        2 * envChainDeltaThree d σ (lam : ℝ) K₀ C₃ k k₀
          (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
            (cubeDatum (by omega) hP m hU u)) := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_cube_sum_sq_le_of_eq_zero hd
  obtain ⟨C₃, CA, hC₃, hCA, hchain⟩ := envCube_error_chain_of_poincare hd lam hσ
  refine ⟨K₀, C₃, CA, hK₀0, hC₃, hCA, ?_⟩
  intro a hP m k k₀ hk₀k hbig hk₀ hU ε hε0 hμ hν γ t hγ0 hγ ht hγt u hu
  have hkm : k + 1 ≤ m := by
    have h : 3 ^ (k + 1) ≤ 3 ^ m := by rw [pow_succ]; omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h
  have hPoincareT (T : TriadicCube d) (hT : T.scale = k)
      (hTU : T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices) :
      ∀ f : Vertex d → ℝ,
        (∀ x, ¬(x ∈ crossingClusterVertices (openEdges a) T ∧ T.IsLatticeInterior x) → f x = 0) →
        ∑ x ∈ crossingClusterVertices (openEdges a) T, f x ^ 2 ≤
          cubeChainPT d K₀ k k₀ * ∑ z ∈ crossingClusterVertices (openEdges a) T, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices (openEdges a) T ∧
              (openGraph (openEdges a)).Adj z (z + unit j) then
              (f (z + unit j) - f z) ^ 2 else 0) := by
    have hpar := TriadicCube.parent_vertices_subset hTU (by change T.scale + 1 ≤ m; rwa [hT])
    have hk : k₀ ≤ T.scale := by rwa [hT]
    have hb := hK₀ (openEdges a) hP T k₀ hk
      (fun x hx => hk₀ x (origin_vertices_subset_succ' m (hpar hx)))
    simpa only [cubeChainPT, hT] using hb
  exact hchain a hP m k k₀ hk₀k hbig hk₀ (cubeChainP d K₀ m k₀) (cubeChainPT d K₀ k k₀)
    (cubeChainP_nonneg d hK₀0 m k₀) (cubeChainPT_nonneg d hK₀0 k k₀)
    (hK₀ (openEdges a) hP ⟨m, 0⟩ k₀ (by change k₀ ≤ m; omega) hk₀) hPoincareT hU hε0 hμ hν hγ0 hγ
    ht hγt u hu

end Rigidity.Conductance
