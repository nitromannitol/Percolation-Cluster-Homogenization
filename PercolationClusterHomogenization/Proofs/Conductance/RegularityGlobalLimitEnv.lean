import PercolationClusterHomogenization.Proofs.Conductance.RegularityHarmonicEnv
import PercolationClusterHomogenization.Proofs.Regularity.CorrectedApproximationSums
import PercolationClusterHomogenization.Proofs.Regularity.CorrectedPolynomialLifts

/-!
# Global harmonic limits of local approximations with conductances

The weighted versions of `GlobalHarmonicLimit` and of the first part of `CorrectedPolynomialLifts`:
geometrically controlled corrections of functions harmonic on growing balls admit a limit that is
harmonic on the whole component. The geometric radii `correctedLiftRadius` and the estimates on the
norms are those of the unit statements; they do not involve the conductances.
-/

namespace Rigidity.Conductance

open Finset Filter LatticeProb LatticeProb.Percolation Rigidity.Proofs.Regularity
open scoped Topology

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The radii `3 X 3^j` are positive for `X > 0` (a copy of a private lemma of the unit file). -/
theorem correctedLiftRadius_pos {X : ℝ} (hX : 0 < X) (j : ℕ) :
    0 < correctedLiftRadius X j := by
  dsimp [correctedLiftRadius]
  positivity

/-- Each radius is three times the previous one. -/
theorem correctedLiftRadius_succ (X : ℝ) (j : ℕ) :
    correctedLiftRadius X (j + 1) = 3 * correctedLiftRadius X j := by
  simp only [correctedLiftRadius, pow_succ]
  ring

/-- The radii tend to infinity for `X > 0`. -/
theorem correctedLiftRadius_tendsto {X : ℝ} (hX : 0 < X) :
    Tendsto (correctedLiftRadius X) atTop atTop := by
  change Tendsto (fun j : ℕ => 3 * X * (3 : ℝ) ^ j) atTop atTop
  exact (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).const_mul_atTop
      (show 0 < 3 * X by positivity)

/-- The radii increase with the index for `X ≥ 0`. -/
theorem correctedLiftRadius_le {X : ℝ} (hX : 0 ≤ X) {i j : ℕ} (hij : i ≤ j) :
    correctedLiftRadius X i ≤ correctedLiftRadius X j := by
  dsimp only [correctedLiftRadius]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) (by positivity)

/-- For `i ≤ j` the `j`-th radius is the `i`-th radius times `3^{j-i}`. -/
theorem correctedLiftRadius_eq_mul_pow (X : ℝ) {i j : ℕ} (hij : i ≤ j) :
    correctedLiftRadius X j = correctedLiftRadius X i * 3 ^ (j - i) := by
  have he : (3 : ℝ) ^ j = 3 ^ i * 3 ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  change 3 * X * (3 : ℝ) ^ j = (3 * X * (3 : ℝ) ^ i) * 3 ^ (j - i)
  rw [he]
  ring

/-- A real power of the ratio of two radii, as a power of `3`. -/
theorem correctedLiftRadius_div_rpow {X : ℝ} (hX : 0 < X) {i j : ℕ}
    (hij : i ≤ j) (z : ℝ) :
    (correctedLiftRadius X i / correctedLiftRadius X j) ^ z =
      ((3 : ℝ) ^ z)⁻¹ ^ (j - i) := by
  have hri : correctedLiftRadius X i ≠ 0 := (correctedLiftRadius_pos hX i).ne'
  have hr : correctedLiftRadius X i / correctedLiftRadius X j = ((3 : ℝ) ^ (j - i))⁻¹ := by
    rw [correctedLiftRadius_eq_mul_pow X hij]
    field_simp
  rw [hr, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num), mul_comm,
    Real.rpow_mul_natCast (by norm_num), inv_pow]

/-- For `i < j` the ratio of the `j`-th radius to a third of the `i`-th one is `9 · 3^{j-1-i}`. -/
theorem correctedLiftRadius_div_third {X : ℝ} (hX : 0 < X) {i j : ℕ} (hij : i < j) :
    correctedLiftRadius X j / (correctedLiftRadius X i / 3) =
      9 * (3 : ℝ) ^ (j - 1 - i) := by
  have hri : correctedLiftRadius X i ≠ 0 := (correctedLiftRadius_pos hX i).ne'
  have he : j - i = (j - 1 - i) + 1 := by omega
  rw [correctedLiftRadius_eq_mul_pow X (Nat.le_of_lt hij), he, pow_succ]
  field_simp
  ring

/-- Pointwise compactness of a sequence of local approximants with bounds on every fixed ball. -/
theorem exists_envGlobalHarmonic_of_ball_bounds (a : Environment d lam)
    (C : OpenComponent (openEdges a))
    (v : ℕ → C → ℝ) (f : C → ℝ) (R B : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ x : C, ∀ᶠ n : ℕ in atTop, envComponentLaplacian a C (v n) x = 0)
    (hB : ∀ j n : ℕ, j ≤ n → componentBallL2 C 0 (R j) (v n - f) ≤ B j) :
    ∃ u : C → ℝ, (∀ x, envComponentLaplacian a C u x = 0) ∧
      ∀ j : ℕ, componentBallL2 C 0 (R j) (u - f) ≤ B j := by
  have hrad (x : C) : ∃ j : ℕ, x ∈ componentEuclideanBall C 0 (R j) := by
    have h := hR.eventually_gt_atTop
      (dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)))
    obtain ⟨j, hj⟩ := h.exists
    exact ⟨j, (mem_componentEuclideanBall _ _ _ _).2 hj⟩
  choose J hJ using hrad
  let b (x : C) : ℝ := ((componentEuclideanBall C 0 (R (J x))).card : ℝ) * B (J x) +
    ∑ n ∈ Finset.range (J x), |v n x - f x|
  have hb₀ (x : C) : 0 ≤ B (J x) :=
    (componentBallL2_nonneg C 0 _ _).trans (hB _ _ le_rfl)
  have hb (n : ℕ) (x : C) : |v n x - f x| ≤ b x := by
    rcases lt_or_ge n (J x) with hn | hn
    · have h := Finset.single_le_sum (f := fun k => |v k x - f x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
      exact h.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hb₀ x)))
    · have h := Rigidity.Proofs.S2.abs_le_card_mul_componentBallL2 C 0 (R (J x)) (v n - f) (hJ x)
      exact h.trans ((mul_le_mul_of_nonneg_left (hB _ _ hn) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  let K : Set (C → ℝ) := Set.pi Set.univ fun x => Set.Icc (f x - b x) (f x + b x)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hvK (n : ℕ) : v n ∈ K := by
    intro x _
    obtain ⟨hl, hr⟩ := abs_le.1 (hb n x)
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  obtain ⟨u, -, φ, hφ, hlim⟩ := hK.isSeqCompact hvK
  have hlim' (x : C) : Tendsto (fun n => v (φ n) x) atTop (𝓝 (u x)) :=
    tendsto_pi_nhds.1 hlim x
  refine ⟨u, fun x => ?_, fun j => ?_⟩
  · have hL : Tendsto (fun n => envComponentLaplacian a C (v (φ n)) x) atTop
        (𝓝 (envComponentLaplacian a C u x)) := by
      unfold envComponentLaplacian
      exact tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul ((hlim' y).sub (hlim' x))
    have hL₀ : ∀ᶠ n : ℕ in atTop, envComponentLaplacian a C (v (φ n)) x = 0 :=
      hφ.tendsto_atTop.eventually (hv x)
    exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (hL₀.mono fun _ h => h.symm))
  · have hL := tendsto_componentBallL2 C 0 (R j) (g := fun n => v (φ n) - f)
      (g₀ := u - f) (fun x => (hlim' x).sub tendsto_const_nhds)
    exact le_of_tendsto hL ((eventually_ge_atTop j).mono fun n hn => hB j (φ n)
      (hn.trans (hφ.id_le n)))

/-- Geometrically controlled corrections of local harmonic functions admit a global limit. -/
theorem exists_envGlobalHarmonic_of_corrected_approximations (a : Environment d lam)
    (C : OpenComponent (openEdges a))
    (P : AddSubgroup (C → ℝ)) (X : ℝ) (hX : 0 < X)
    (v w : ℕ → C → ℝ) (f : C → ℝ) (A Pbound Tbound : ℕ → ℝ) {ra rb : ℝ}
    (ha₀ : 0 ≤ ra) (ha : ra < 1) (hb₀ : 0 ≤ rb) (hb : rb < 1)
    (hPbound : ∀ j, 0 ≤ Pbound j) (hTbound : ∀ j, 0 ≤ Tbound j)
    (hglobal : ∀ g ∈ P, ∀ x, envComponentLaplacian a C g x = 0)
    (hv : ∀ j, EnvHarmonicOnBall a C (v j) (correctedLiftRadius X j))
    (hw : ∀ j, w j ∈ P)
    (hV : ∀ j, componentBallL2 C 0 (correctedLiftRadius X j) (v j - f) ≤ A j)
    (hPast : ∀ j i : ℕ, i < j →
      componentBallL2 C 0 (correctedLiftRadius X j) (w i) ≤ Pbound j * ra ^ (j - 1 - i))
    (hLater : ∀ j i : ℕ, j ≤ i →
      componentBallL2 C 0 (correctedLiftRadius X j) (v (i + 1) - v i - w i) ≤
        Tbound j * rb ^ (i - j)) :
    ∃ u : C → ℝ, (∀ x, envComponentLaplacian a C u x = 0) ∧ ∀ j : ℕ,
      componentBallL2 C 0 (correctedLiftRadius X j) (u - f) ≤
        A j + Pbound j / (1 - ra) + Tbound j / (1 - rb) := by
  classical
  let N : ℕ → AddGroupSeminorm (C → ℝ) := fun j =>
    componentBallSeminorm C 0 (correctedLiftRadius X j)
  let U : ℕ → C → ℝ := fun n => v n - ∑ i ∈ range n, w i
  have hsum (n : ℕ) : (∑ i ∈ range n, w i) ∈ P := P.sum_mem fun i _ => hw i
  have hR := correctedLiftRadius_tendsto hX
  have hlocal (x : C) : ∀ᶠ n : ℕ in atTop, envComponentLaplacian a C (U n) x = 0 := by
    filter_upwards [hR.eventually_gt_atTop
      (dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding
      (0 : Vertex d)) + 1)] with n hn
    have hx : x ∈ componentEuclideanBall C 0 (correctedLiftRadius X n) := by
      rw [mem_componentEuclideanBall]
      linarith
    have hnb : ∀ y : C, (componentGraph C).Adj x y →
        y ∈ componentEuclideanBall C 0 (correctedLiftRadius X n) := by
      intro y hxy
      rw [mem_componentEuclideanBall]
      have hadj : (openGraph (openEdges a)).Adj x.val y.val := hxy
      have hdist := dist_le_one_of_lattice_adj_general (openGraph_le (openEdges a) hadj)
      have ht := dist_triangle (latticeEuclideanEmbedding y.val)
        (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d))
      linarith
    dsimp [U]
    rw [envComponentLaplacian_sub, hv n x hx hnb, hglobal _ (hsum n) x, sub_zero]
  have hB : ∀ j n : ℕ, j ≤ n →
      componentBallL2 C 0 (correctedLiftRadius X j) (U n - f) ≤
        A j + Pbound j / (1 - ra) + Tbound j / (1 - rb) := by
    intro j n hjn
    exact seminorm_corrected_approximations_le N v w f A Pbound Tbound
      ha₀ ha hb₀ hb hPbound hTbound hV hPast hLater j n hjn
  exact exists_envGlobalHarmonic_of_ball_bounds a C U f (correctedLiftRadius X)
    (fun j => A j + Pbound j / (1 - ra) + Tbound j / (1 - rb)) hR hlocal hB

end Rigidity.Conductance
