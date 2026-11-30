import PercolationClusterHomogenization.Proofs.Dirichlet.MesoscopicReachPoincare
import PercolationClusterHomogenization.Proofs.Dirichlet.ReachMomentChainBound
import PercolationClusterHomogenization.Proofs.Cluster.GeneralBoundN

/-!
# The Dirichlet error chain with normalized reach moments

Normalized reach moments on the domain and its mesoscopic tiles give squared-side Poincaré
constants. These constants yield the Section 6 error rate without a growing partition-cap factor.
-/

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

namespace Rigidity.Dirichlet

variable {d : ℕ}

/-- The zero-cap chain constant dominates the normalized squared-side Poincaré constant. -/
theorem mul_side_sq_le_cubeChainP (d : ℕ) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    C * ((3 : ℝ) ^ m) ^ 2 ≤ cubeChainP d C m 0 := by
  have hfac : (1 : ℝ) ≤ 1 + 3 ^ d / (3 ^ d - 1) * 3 ^ (d * 0) := by
    simp only [mul_zero, pow_zero, mul_one]
    exact le_add_of_nonneg_right (three_pow_div_three_pow_sub_one_nonneg d)
  have hside : ((3 : ℝ) ^ m) ^ 2 ≤ ((3 : ℝ) ^ (m + 1)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hval : 0 ≤ C * ((3 : ℝ) ^ (m + 1)) ^ 2 := by positivity
  have hbase : C * ((3 : ℝ) ^ m) ^ 2 ≤ C * ((3 : ℝ) ^ (m + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left hside hC
  unfold cubeChainP
  simp only [pow_zero, one_pow]
  nlinarith [mul_nonneg (sub_nonneg.2 hfac) hval]

/-- A fixed normalized reach moment on the domain and each tile gives a canonical Dirichlet
error rate, conditional on the stated bounds for the datum and the mesoscopic energy errors. -/
theorem exists_cube_error_rate_of_normalized_reach (hd : 2 ≤ d) {σ K : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ K) :
    ∃ C C₃ CA : ℝ, 0 ≤ C ∧ 0 ≤ C₃ ∧ 0 ≤ CA ∧
    ∀ (ω : Configuration d) (hP : PartitionEvent ω) (m k k₀ : ℕ),
      2 * k₀ ≤ k →
      2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ 3 ^ m →
      (∀ x ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ k₀) →
      (∑ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
        partitionReach ω z ^ (d * d) ≤ ENNReal.ofReal (K * (⟨m, 0⟩ : TriadicCube d).latticeVolume)) →
      (∀ T ∈ (⟨m, 0⟩ : TriadicCube d).subcubesAt k,
        ∑ z ∈ T.toIntegerCube.vertices, partitionReach ω z ^ (d * d) ≤
          ENNReal.ofReal (K * T.latticeVolume)) →
      ∃ hU : PartitionResolved ω ⟨m, 0⟩,
      ∀ {ε γ t E A2 At c₀ : ℝ}, 0 ≤ ε → 0 < γ → γ ≤ 1 / 16 → 2 < t →
      γ * (t / (t - 2)) < 1 → 0 ≤ E → 0 ≤ A2 → 0 ≤ At →
      c₀ ≤ 1 / 2 → c₀ ≤ 4 * (1 - 2 / t) → c₀ ≤ 4 * γ → 8 * k ≤ m + 7 →
      ε ≤ E * ((3 : ℝ) ^ k) ^ (-c₀) →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ q : Fin d → ℝ, |(∑ j, q j ^ 2 / σ) / 2 + cubeMu ω T q| ≤ ε * ∑ j, q j ^ 2) →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ ξ : Fin d → ℝ, |cubeNu ω T ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤ ε * ∑ j, ξ j ^ 2) →
      ∀ (u : Vertex d → ℝ) (M : ℝ), 0 ≤ M →
      (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x) ∈ cubeHarmonic ω ⟨m, 0⟩ →
      innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube (cubeDatum (by omega) hP m hU u) ≤
        ((3 : ℝ) ^ m) ^ d * (A2 * M ^ 2) →
      innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube (cubeDatum (by omega) hP m hU u) t /
        ((3 : ℝ) ^ m) ^ d ≤ At * M ^ t →
      ∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩,
        (u x - dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
          (cubeDatum (by omega) hP m hU u) x) ^ 2 ≤
      cubeChainBound d σ (E + 4 * d) γ t A2 At C C₃ CA *
        (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2 * ((3 : ℝ) ^ k) ^ (-c₀)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, hC, hPoinc⟩ := exists_cube_sum_sq_le_of_eq_zero_normalized_reach hd hK
  obtain ⟨C₃, CA, hC₃, hCA, hchain⟩ := cube_error_chain_of_poincare hd hσ
  refine ⟨C, C₃, CA, hC, hC₃, hCA, ?_⟩
  intro ω hP m k k₀ hcap hbig hsize hmU hmT
  have hk₀k : k₀ ≤ k := by omega
  have hkm : k ≤ m := by
    have h : 3 ^ k ≤ 3 ^ m := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h
  have hU : PartitionResolved ω ⟨m, 0⟩ := by
    intro x hx
    exact (hsize x (origin_vertices_subset_succ' m hx)).trans (hk₀k.trans hkm)
  have hpU : ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧
        (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩, f x ^ 2 ≤
        cubeChainP d C m 0 * ∑ z ∈ crossingClusterVertices ω ⟨m, 0⟩, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧
            (openGraph ω).Adj z (z + unit j) then (f (z + unit j) - f z) ^ 2 else 0) := by
    intro f hf
    refine (hPoinc ω hP ⟨m, 0⟩ hU hmU f hf).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_side_sq_le_cubeChainP d hC m)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hpT : ∀ T : TriadicCube d, T.scale = k →
      T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices ω T ∧ T.IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices ω T, f x ^ 2 ≤
        cubeChainPT d C k 0 * ∑ z ∈ crossingClusterVertices ω T, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices ω T ∧ (openGraph ω).Adj z (z + unit j) then
            (f (z + unit j) - f z) ^ 2 else 0) := by
    intro T hT hsub f hf
    have hres : PartitionResolved ω T := by
      intro x hx
      rw [hT]
      exact (hsize x (origin_vertices_subset_succ' m (hsub hx))).trans hk₀k
    have hm := hmT T (mem_subcubesAt_of_subset_general hT hsub)
    refine (hPoinc ω hP T hres hm f hf).trans ?_
    apply mul_le_mul_of_nonneg_right _
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    rw [hT]
    exact mul_side_sq_le_cubeChainP d hC k
  refine ⟨hU, ?_⟩
  intro ε γ t E A2 At c₀ hε0 hγ0 hγ ht hγt hE hA2 hAt hc₀ hc₀t hc₀γ h8k hε hμ hν u M hM hu hS2 hSt
  have h := hchain ω hP m k k₀ hk₀k hbig hsize (cubeChainP d C m 0)
    (cubeChainPT d C k 0) (cubeChainP_nonneg d hC m 0) (cubeChainPT_nonneg d hC k 0)
    hpU hpT hU hε0 hμ hν hγ0 hγ ht hγt u hu
  have hr := cube_chain_le_of_side_poincare (by omega : 1 ≤ d) hσ ht hγ0 hγt hE hA2 hAt hM hC
    hC₃ hCA hc₀ hc₀t hc₀γ h8k hcap hε (innerSqSum_nonneg _ _) hS2
    (innerRpowSum_nonneg _ _ _) hSt
  exact h.trans hr

end Rigidity.Dirichlet
