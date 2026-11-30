import PercolationClusterHomogenization.Proofs.Dirichlet.ArbitraryDatumNuTrial
import PercolationClusterHomogenization.Proofs.Dirichlet.ReachMomentErrorChain
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedDatumMoments

/-!
# The mesoscopic trial for a datum with a higher gradient moment
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ}

/-- The tile trial has a small energy error and a squared-distance error of
the order of the squared tile side, with a fixed-moment Poincaré constant. -/
theorem exists_cube_nu_trial_of_gradient_moment (hd : 2 ≤ d)
    {σ γ q E P A₂ Aₜ b : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 16)
    (hq : 1 < q) (hγq : γ * (q / (q - 1)) < 1)
    (hE : 0 ≤ E) (hP : 0 ≤ P) (hA₂ : 0 ≤ A₂) (hAₜ : 0 ≤ Aₜ)
    (hb : b ≤ 1 / 2) (hbq : b ≤ 4 * (1 - 1 / q)) (hbγ : b ≤ 4 * γ) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ (ω : Configuration d) (hPω : PartitionEvent ω)
      (m k k₀ : ℕ), 2 * k₀ ≤ k → 8 * k ≤ m + 7 →
      2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ 3 ^ m →
      (∀ x ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ k₀) →
      (∀ T : TriadicCube d, T.scale = k →
        T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → ∀ g : Vertex d → ℝ,
        (∀ x, ¬(x ∈ crossingClusterVertices ω T ∧ T.IsLatticeInterior x) → g x = 0) →
        ∑ x ∈ crossingClusterVertices ω T, g x ^ 2 ≤
          (P * ((3 : ℝ) ^ T.scale) ^ 2) * ∑ z ∈ crossingClusterVertices ω T, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices ω T ∧ (openGraph ω).Adj z (z + unit j) then
              (g (z + unit j) - g z) ^ 2 else 0)) →
      PartitionResolved ω ⟨m, 0⟩ → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ E * ((3 : ℝ) ^ k) ^ (-b) →
      (∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
        ∀ ξ : Fin d → ℝ, |cubeNu ω T ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤ ε * ∑ j, ξ j ^ 2) →
      ∀ (f : Vertex d → ℝ) (M : ℝ), 0 ≤ M →
      let U : TriadicCube d := ⟨m, 0⟩
      let Q := U.toIntegerCube
      let Z := ((3 : ℝ) ^ m) ^ d * M ^ 2
      let w := dirichletSolution (constCond fun _ => σ) (cubeInterior Q) f
      innerEdgeEnergy (constCond fun _ => σ) Q f ≤ σ * A₂ * Z →
      (∑ x ∈ Q.vertices, (∑ j : Fin d, (f (x + unit j) - f x) ^ 2) ^ q) ≤
        Aₜ * (((3 : ℝ) ^ m) ^ d * M ^ (2 * q)) →
      ∃ v : Vertex d → ℝ,
        innerEdgeEnergy (cubeCond ω U) Q v ≤
          innerEdgeEnergy (constCond fun _ => σ) Q w + C₂ * Z * ((3 : ℝ) ^ k) ^ (-b) ∧
        (∑ x ∈ crossingClusterVertices ω U, (v x - w x) ^ 2) ≤ C₃ * Z * ((3 : ℝ) ^ k) ^ 2 := by
  have ht : 2 < 2 * q := by linarith
  have hγt : γ * (2 * q / (2 * q - 2)) < 1 := by
    rw [show 2 * q / (2 * q - 2) = q / (q - 1) by field_simp]
    exact hγq
  have hbt : b ≤ 4 * (1 - 2 / (2 * q)) := by
    rw [show (2 : ℝ) / (2 * q) = 1 / q by field_simp]
    exact hbq
  obtain ⟨C₃, CA, hC₃, hCA, htrial⟩ := cube_nu_trial_of_poincare hd hσ
  let H₂ := cubeChainBoundTwo d σ (E + 4 * d) γ (2 * q) P CA A₂ (d * Aₜ)
  let H₃ := (180 * P + 2 * C₃) * A₂
  have hH₂ : 0 ≤ H₂ := cubeChainBoundTwo_nonneg hσ hγt (by positivity) hA₂ (by positivity) hP hCA
  have hH₃ : 0 ≤ H₃ := by dsimp [H₃]; positivity
  refine ⟨H₂, H₃, hH₂, hH₃, ?_⟩
  intro ω hPω m k k₀ hcap hkm hbig hsize hPT hU ε hε₀ hε hν f M hM
  dsimp only
  intro hE₂ hEt
  let U : TriadicCube d := ⟨m, 0⟩
  let Q := U.toIntegerCube
  let V := ((3 : ℝ) ^ m) ^ d
  have hS₂ : innerSqSum Q f ≤ V * (A₂ * M ^ 2) := by
    rw [innerEdgeEnergy_constCond_eq_mul_innerSqSum] at hE₂
    apply (mul_le_mul_iff_left₀ hσ).1
    dsimp only [V]
    linarith only [hE₂]
  have hSt : innerRpowSum Q f (2 * q) / V ≤ (d : ℝ) * Aₜ * M ^ (2 * q) := by
    have h := innerRpowSum_le_sum_directed_energy_rpow Q f (σ := 1) (by norm_num) (by linarith : 0 ≤ q)
    simp only [Real.one_rpow, mul_one, one_mul] at h
    apply (div_le_iff₀ (show 0 < V by dsimp [V]; positivity)).2
    exact (h.trans (mul_le_mul_of_nonneg_left hEt (Nat.cast_nonneg _))).trans_eq (by dsimp [V]; ring)
  have hPT' (T : TriadicCube d) (hT : T.scale = k) (hTU : T.vertices ⊆ U.vertices)
      (g : Vertex d → ℝ)
      (hg : ∀ x, ¬(x ∈ crossingClusterVertices ω T ∧ T.IsLatticeInterior x) → g x = 0) :
      ∑ x ∈ crossingClusterVertices ω T, g x ^ 2 ≤
        cubeChainPT d P k 0 * ∑ z ∈ crossingClusterVertices ω T, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices ω T ∧ (openGraph ω).Adj z (z + unit j) then
            (g (z + unit j) - g z) ^ 2 else 0) := by
    refine (hPT T hT hTU g hg).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    rw [hT]
    exact mul_side_sq_le_cubeChainP d hP k
  obtain ⟨h₂, h₃⟩ := htrial ω hPω m k k₀ (by omega) hbig hsize
    (cubeChainPT d P k 0) (cubeChainPT_nonneg d hP k 0) hPT' hU hε₀ hν hγ hγ₁ ht hγt f
  have h := cube_nu_trial_error_le_of_side_poincare (by omega : 1 ≤ d) hσ ht hγ hγt
    hE hA₂ (mul_nonneg (Nat.cast_nonneg _) hAₜ) hM hP hC₃ hCA hb hbt hbγ hkm hcap hε
    (innerSqSum_nonneg Q f) hS₂ (innerRpowSum_nonneg Q f _) hSt
  refine ⟨_, h₂.trans (add_le_add le_rfl ?_), h₃.trans ?_⟩
  · exact h.1.trans_eq (by dsimp only [H₂, V]; ring)
  · exact h.2.trans_eq (by dsimp only [H₃, V]; ring)

end Rigidity.Dirichlet
