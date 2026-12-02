import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralErrorChain

/-!
# The ν trial for arbitrary lattice data

The tile-maximizer cutoff patch satisfies the energy and squared-distance estimates of the
Section 6 comparison for any lattice datum.
-/

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Dirichlet

variable {d : ℕ}

/-- The tile-maximizer trial obeys the two comparison estimates for any lattice datum. -/
theorem cube_nu_trial_of_poincare (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₃ CA : ℝ, 0 ≤ C₃ ∧ 0 ≤ CA ∧
    ∀ (ω : Configuration d), PartitionEvent ω → ∀ (m k k₀ : ℕ), k₀ ≤ k →
      2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ 3 ^ m →
      (∀ x ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ k₀) →
      ∀ (PT : ℝ), 0 ≤ PT →
      (∀ T : TriadicCube d, T.scale = k →
        T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → ∀ g : Vertex d → ℝ,
        (∀ x, ¬(x ∈ crossingClusterVertices ω T ∧ T.IsLatticeInterior x) → g x = 0) →
        ∑ x ∈ crossingClusterVertices ω T, g x ^ 2 ≤
          PT * ∑ z ∈ crossingClusterVertices ω T, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices ω T ∧ (openGraph ω).Adj z (z + unit j) then
              (g (z + unit j) - g z) ^ 2 else 0)) →
      PartitionResolved ω ⟨m, 0⟩ → ∀ {ε : ℝ}, 0 ≤ ε →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ ξ : Fin d → ℝ, |cubeNu ω T ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤ ε * ∑ j, ξ j ^ 2) →
      ∀ {γ t : ℝ}, 0 < γ → γ ≤ 1 / 16 → 2 < t → γ * (t / (t - 2)) < 1 →
      ∀ f : Vertex d → ℝ,
      let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
      let w := dirichletSolution (constCond fun _ => σ) (cubeInterior Q) f
      let v := patch (cubeCutoff (cornerCube (blockCorner m k (3 ^ (4 * k)))
          (blockCount m k (3 ^ (4 * k)) * 3 ^ k)) (3 ^ (3 * k)))
        (cubeTilePatch ω k (blockCorner m k (3 ^ (4 * k))) w) w
      innerEdgeEnergy (cubeCond ω ⟨m, 0⟩) Q v ≤
        innerEdgeEnergy (constCond fun _ => σ) Q w +
          cubeChainDeltaTwoWithPoincare d σ ε γ t PT CA m k k₀
            (innerSqSum Q f) (innerRpowSum Q f t) ∧
      ∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩, (v x - w x) ^ 2 ≤
        cubeChainDeltaThreeWithPoincare σ PT C₃ k (innerSqSum Q f) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₃, hC₃, h3⟩ := exists_sum_sq_patch_sub_le_inner (d := d) hd0 (fun _ => σ)
    hσ (fun _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨CA, hCA, hA⟩ := cube_exists_sum_tiles_sq_dirichletSolution_sub_le hd0 hσ
  refine ⟨C₃, CA, hC₃, hCA, ?_⟩
  intro ω hP m k k₀ hk₀k hbig hk₀ PT hPT hPoincareT hU ε hε0 hν γ t hγ0 hγ ht hγt f
  obtain ⟨hsub, hT1, hT2⟩ := blockGeometry (d := d) (m := m) (k := k) (r := 3 ^ (4 * k)) hbig
  have hdiv := blockCorner_dvd (d := d) m k (3 ^ (4 * k))
  have hkU : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ k₀ :=
    fun x hx => hk₀ x (origin_vertices_subset_succ' m hx)
  have hkUk : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ k :=
    fun x hx => (hkU x hx).trans hk₀k
  have hsz : (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size = 3 ^ m := rfl
  have hV : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) ^ d := by
    have : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos (by norm_num : 0 < 3) m
    exact pow_pos this d
  have h63 := cube_lemmaSixThree (ρ := 3 ^ (3 * k)) hd0 hP hkUk hσ f
    (by positivity) hdiv (blockCount m k (3 ^ (4 * k))) hsub hT1 hT2 (by positivity) hγ0 hγ ht hγt
  rw [hsz] at h63
  have h63' := le_add_add_mul_of_div_le hV h63
  have hS2uh := innerSqSum_dirichletSolution_le hd0 hσ (⟨m, 0⟩ : TriadicCube d).toIntegerCube f
  have htile := cube_sum_tileError_le hd0 hP hk₀k hU hkU hε0 hν hdiv
    (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) f) hsub
  have hpatch := sum_sq_cubeTilePatch_tiles_le_of_poincare hd0 hPT hP hk₀k hkU hPoincareT hdiv
    (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) f) hsub
  have haff := hA (⟨m, 0⟩ : TriadicCube d).toIntegerCube f (3 ^ (4 * k))
    (by positivity) (blockCorner m k (3 ^ (4 * k))) (blockCount m k (3 ^ (4 * k))) (3 ^ k)
    (by positivity) hsub
  have hlay := cube_layer_energy_div_le (⟨m, 0⟩ : TriadicCube d).toIntegerCube
    (by rw [hsz]; positivity) f hσ.le
    (3 ^ (4 * k) + 3 + 3 * 3 ^ k + 3 ^ (3 * k) + 3 ^ k + 1) ht.le
  have hhardy := cube_hardy_term_le (⟨m, 0⟩ : TriadicCube d).toIntegerCube f ht.le
  rw [hsz] at hlay hhardy
  have hγt' : 0 < 1 - γ * (t / (t - 2)) := by linarith
  have h₂ : innerEdgeEnergy (cubeCond ω ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (patch (cubeCutoff (cornerCube (blockCorner m k (3 ^ (4 * k)))
            (blockCount m k (3 ^ (4 * k)) * 3 ^ k)) (3 ^ (3 * k)))
          (cubeTilePatch ω k (blockCorner m k (3 ^ (4 * k)))
            (dirichletSolution (constCond fun _ => σ)
              (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) f))
          (dirichletSolution (constCond fun _ => σ)
            (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) f)) ≤
      innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) f) +
        cubeChainDeltaTwoWithPoincare d σ ε γ t PT CA m k k₀
          (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube f)
          (innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube f t) := by
    refine h63'.trans (add_le_add le_rfl ?_)
    unfold cubeChainDeltaTwoWithPoincare
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hV.le)
    · refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_left (htile.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hS2uh (by positivity)) (by positivity))) (by positivity)
      · gcongr
        exact hS2uh
      · refine mul_le_mul_of_nonneg_left (add_le_add ?_ haff) (by positivity)
        exact hpatch.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS2uh (by norm_num)) hPT)
    · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlay (by norm_num))
        (mul_le_mul_of_nonneg_left hhardy ?_)) (by positivity)
      have h1 : 0 ≤ ((2 * (d : ℝ)) ^ (t / (t - 2)) / (1 - γ * (t / (t - 2)))) ^ (1 - 2 / t) :=
        Real.rpow_nonneg (div_nonneg (by positivity) hγt'.le) _
      positivity
  have h3' := h3 (⟨m, 0⟩ : TriadicCube d).toIntegerCube f (3 ^ (4 * k))
    (by positivity) (blockCorner m k (3 ^ (4 * k))) (blockCount m k (3 ^ (4 * k))) (3 ^ k)
    (by positivity) hsub (3 ^ (3 * k)) (crossingClusterVertices ω ⟨m, 0⟩)
    (Finset.filter_subset _ _)
    (cubeTilePatch ω k (blockCorner m k (3 ^ (4 * k))) (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) f))
  have h₃ := h3'.trans (show _ ≤ cubeChainDeltaThreeWithPoincare σ PT C₃ k
      (innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube f) by
    unfold cubeChainDeltaThreeWithPoincare
    exact add_le_add (mul_le_mul_of_nonneg_left (hpatch.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS2uh (by norm_num)) hPT))
      (by norm_num)) le_rfl)
  exact ⟨h₂, h₃⟩

end Rigidity.Dirichlet
