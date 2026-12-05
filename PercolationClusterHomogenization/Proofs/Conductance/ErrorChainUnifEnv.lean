import PercolationClusterHomogenization.Proofs.Conductance.ErrorChainEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.HomogenizedSolution

/-!
# The error chain with constants independent of the homogenized conductance

`envCube_error_chain` (`ErrorChainEnv.lean`) fixes `σ` before it chooses the constants `C₃` and
`C_A`, because the unit lemmas it uses are stated for a conductance vector given in advance. For
the constant conductance `σ` the homogenized solution does not depend on `σ`
(`dirichletSolution_constCond_eq`), so the constants obtained at `σ = 1` serve for every `σ > 0`
(`exists_sum_sq_patch_sub_le_inner_unif`, `cube_exists_sum_tiles_sq_dirichletSolution_sub_le_unif`).
The statements `envCube_error_chain_of_poincare_unif` and `envCube_error_chain_unif` are those of
`ErrorChainEnv.lean` with `∃ K₀ C₃ CA` placed before `σ`; the proofs are the same. This is what
allows the constants of Theorem 1 to depend on a bound `c ≤ σ ≤ c⁻¹` only.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ}

/-- The homogenized solution for a constant conductance does not depend on the constant. -/
theorem dirichletSolution_constCond_eq (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) (U : Finset (Vertex d))
    (w : Vertex d → ℝ) :
    dirichletSolution (constCond fun _ => σ) U w =
      dirichletSolution (constCond fun _ => (1 : ℝ)) U w := by
  symm
  refine eq_dirichletSolution hd (constCond fun _ => σ) (fun _ => hσ) U w _
    (fun x hx => dirichletSolution_eq_of_not_mem _ U w hx) (fun x hx => ?_)
  rw [condLaplacian_constCond_smul, condLaplacian_dirichletSolution hd
    (constCond fun _ => (1 : ℝ)) (fun _ => one_pos) U w x hx, mul_zero]

/-- The constant of the patch estimate of Lemma 6.3 (iii) at the conductance `σ` is independent of
`σ`. -/
theorem exists_sum_sq_patch_sub_le_inner_unif (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, 0 < σ → ∀ (Q : IntegerCube d) (w : Vertex d → ℝ) (r : ℕ),
      0 < r → ∀ (z : Vertex d) (M N : ℕ), 0 < N →
      (cornerCube z ((M + 1) * N)).vertices ⊆ (shrinkCube Q (r + 3)).vertices →
      ∀ (ρ : ℕ) (U : Finset (Vertex d)), U ⊆ Q.vertices → ∀ v : Vertex d → ℝ,
      ∑ x ∈ U, (patch (cubeCutoff (cornerCube z (M * N)) ρ) v
          (dirichletSolution (constCond fun _ => σ) (cubeInterior Q) w) x -
            dirichletSolution (constCond fun _ => σ) (cubeInterior Q) w x) ^ 2 ≤
        2 * ∑ i ∈ (cornerCube 0 M).vertices, ∑ x ∈ (cornerCube (z + (N : ℤ) • i) N).vertices,
            (v x - cubeAffine N (dirichletSolution (constCond fun _ => σ) (cubeInterior Q) w)
              (z + (N : ℤ) • i) x) ^ 2 +
          2 * (C * (N : ℝ) ^ 4 / (r : ℝ) ^ 2 * (σ / σ * ∑ x ∈ Q.vertices, ∑ k : Fin d,
            (if x + unit k ∈ Q.vertices then (w (x + unit k) - w x) ^ 2 else 0))) := by
  obtain ⟨C, hC, h1⟩ := exists_sum_sq_patch_sub_le_inner hd (fun _ => (1 : ℝ)) (lam := 1) (Λ := 1)
    one_pos (fun _ => ⟨le_rfl, le_rfl⟩)
  refine ⟨C, hC, fun {σ} hσ Q w r hr z M N hN hsub ρ U hU v => ?_⟩
  rw [dirichletSolution_constCond_eq hd hσ, div_self hσ.ne', one_mul]
  have h := h1 Q w r hr z M N hN hsub ρ U hU v
  rwa [div_one, one_mul] at h

/-- The constant of the affine approximation of the homogenized solution on the tiles is
independent of `σ`. -/
theorem cube_exists_sum_tiles_sq_dirichletSolution_sub_le_unif (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, 0 < σ → ∀ (Q : IntegerCube d) (w : Vertex d → ℝ) (r : ℕ),
      0 < r → ∀ (z : Vertex d) (M N : ℕ), 0 < N →
      (cornerCube z ((M + 1) * N)).vertices ⊆ (shrinkCube Q (r + 3)).vertices →
      ∑ i ∈ (cornerCube 0 M).vertices, ∑ x ∈ (cornerCube (z + (N : ℤ) • i) N).vertices,
          (dirichletSolution (constCond fun _ => σ) (cubeInterior Q) w x -
            cubeAffine N (dirichletSolution (constCond fun _ => σ) (cubeInterior Q) w)
              (z + (N : ℤ) • i) x) ^ 2 ≤
        C * (N : ℝ) ^ 4 / (r : ℝ) ^ 2 * ∑ x ∈ Q.vertices, ∑ k : Fin d,
          (if x + unit k ∈ Q.vertices then (w (x + unit k) - w x) ^ 2 else 0) := by
  obtain ⟨C, hC, h1⟩ := cube_exists_sum_tiles_sq_dirichletSolution_sub_le hd (σ := 1) one_pos
  refine ⟨C, hC, fun {σ} hσ Q w r hr z M N hN hsub => ?_⟩
  rw [dirichletSolution_constCond_eq hd hσ]
  exact h1 Q w r hr z M N hN hsub

/-- **The error chain of Section 6** in every dimension `d ≥ 2`. -/
theorem envCube_error_chain_of_poincare_unif (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) :
    ∃ C₃ CA : ℝ, 0 ≤ C₃ ∧ 0 ≤ CA ∧ ∀ {σ : ℝ}, 0 < σ →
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
  obtain ⟨C₃, hC₃, h3u⟩ := exists_sum_sq_patch_sub_le_inner_unif (d := d) hd0
  obtain ⟨CA, hCA, hAu⟩ := cube_exists_sum_tiles_sq_dirichletSolution_sub_le_unif (d := d) hd0
  refine ⟨C₃, CA, hC₃, hCA, ?_⟩
  intro σ hσ a hP m k k₀ hk₀k hbig hk₀ P PT hP0 hPT hPoincare hPoincareT hU ε hε0 hμ hν γ t hγ0 hγ
    ht hγt u hu
  have h3 := @h3u σ hσ
  have hA := @hAu σ hσ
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
theorem envCube_error_chain_unif (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) :
    ∃ K₀ C₃ CA : ℝ, 0 ≤ K₀ ∧ 0 ≤ C₃ ∧ 0 ≤ CA ∧ ∀ {σ : ℝ}, 0 < σ →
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
  obtain ⟨C₃, CA, hC₃, hCA, hchain⟩ := envCube_error_chain_of_poincare_unif hd lam
  refine ⟨K₀, C₃, CA, hK₀0, hC₃, hCA, ?_⟩
  intro σ hσ a hP m k k₀ hk₀k hbig hk₀ hU ε hε0 hμ hν γ t hγ0 hγ ht hγt u hu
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
  exact hchain hσ a hP m k k₀ hk₀k hbig hk₀ (cubeChainP d K₀ m k₀) (cubeChainPT d K₀ k k₀)
    (cubeChainP_nonneg d hK₀0 m k₀) (cubeChainPT_nonneg d hK₀0 k k₀)
    (hK₀ (openEdges a) hP ⟨m, 0⟩ k₀ (by change k₀ ≤ m; omega) hk₀) hPoincareT hU hε0 hμ hν hγ0 hγ
    ht hγt u hu

end Rigidity.Conductance
