import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuExpectEnv
import PercolationClusterHomogenization.Proofs.Conductance.RestrictQuadCoarsenEnv
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrix
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrixTwo
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.UniformBoundsEnv

/-!
# Lemma 5.8 of Armstrong and Dario for `mu` with conductances: the part independent of the weak
convergence

The weighted version of the part of `Proofs/Cluster/GeneralFlatnessMu.lean` that does not use the
weak convergence `GeneralWeakConvHolds` (Lemma 5.7). With `u = envCubeMuMinimizer a □_m q`:

* the pointwise bound of the multiscale Poincare inequality with the subcube averages split as in
  (5.36) (`sum_centers_coarsen_envMu_le`, `exists_envCubeMuFlatness_le_pointwise`);
* the measurability of the coarsened minimizers across an edge, by polarization through
  `envCubeMuGen` (`measurable_envCubeMuMinimizer_edge`), and of the energy and the quantity of
  Lemma 5.5 (`aemeasurable_cubeCoarseEnergy_envCubeMuMinimizer`,
  `aemeasurable_envCubeMuRestrictError`);
* the bounds of the finite-volume matrices `ā_{□_n}⁻¹ = envCubeAhomInvFinite h n`
  (`exists_abs_envCubeAhomInvFinite_le`, `exists_sum_sq_envCubeAhomInvFinite_mulVec_sub_le`).

The statements are the unit ones at `ω = openEdges a` with the weighted minimizers, `τ_k` is
`envCubeTau h k` and the matrices are the weighted ones; no constant changes are made here (the
constants of the weighted inputs are those of `FiniteVolumeMatrix.lean`). The spatial average
`envCubeMuGradAvg` is defined here; the final expectation theorem, which also uses Lemma 5.7 with
conductances (`exists_lintegral_envCubeMuGradAvg_sub_le`), is in `FlatnessMuExpectEnv.lean`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The spatial average `|V|⁻¹ ⟨e_j, ∇[u(·, V, q)]_𝒫⟩_V` of the coarsened gradient of the weighted
minimizer of `μ(V, q)`. -/
noncomputable def envCubeMuGradAvg (a : Environment d lam) (V : TriadicCube d) (q : Fin d → ℝ)
    (j : Fin d) : ℝ :=
  cubeCoarsePairing (openEdges a) V (Pi.single j 1) (envCubeMuMinimizer a V q) / V.latticeVolume

/-- **The subcube averages of the coarsened gradient of a minimizer of `μ`**, split as in the
proof of (5.36) of Armstrong and Dario. -/
theorem sum_centers_coarsen_envMu_le {a : Environment d lam} {m k : ℕ} (hk : k ≤ m) (z : Vertex d)
    (q ξ c : Fin d → ℝ) :
    ((Rigidity.Proofs.Multiscale.centers m z k).card : ℝ)⁻¹ *
        ∑ y ∈ Rigidity.Proofs.Multiscale.centers m z k, ∑ j : Fin d,
          ((((3 : ℝ) ^ k) ^ d)⁻¹ * Rigidity.Proofs.Multiscale.gradSum
            (Rigidity.Proofs.Multiscale.subcube k y)
            (fun x => cubeExtend (openEdges a) ⟨m, z⟩ (envCubeMuMinimizer a ⟨m, z⟩ q)
              (partitionAnchor (openEdges a) x)) j -
              ξ j) ^ 2 ≤
      3 * envCubeMuRestrictError a ⟨m, z⟩ k q +
      3 * ((((⟨m, z⟩ : TriadicCube d).subcubesAt k).card : ℝ)⁻¹ *
        ∑ V ∈ (⟨m, z⟩ : TriadicCube d).subcubesAt k, ∑ j : Fin d,
          (envCubeMuGradAvg a V q j - c j) ^ 2) +
      3 * ∑ j : Fin d, (c j - ξ j) ^ 2 := by
  set U : TriadicCube d := ⟨m, z⟩ with hU
  set w : Vertex d → ℝ := fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
    (partitionAnchor (openEdges a) x)
    with hw
  have hcard := card_subcubesAt_eq_general (d := d) hk z
  rw [← hU] at hcard
  have hc : (0 : ℝ) < (Rigidity.Proofs.Multiscale.centers m z k).card := by
    rw [Rigidity.Proofs.Multiscale.card_centers hk]
    positivity
  rw [Rigidity.Proofs.Multiscale.sum_centers hk z (fun B => ∑ j : Fin d,
    ((((3 : ℝ) ^ k) ^ d)⁻¹ * Rigidity.Proofs.Multiscale.gradSum B w j - ξ j) ^ 2)]
  rw [envCubeMuRestrictError, cubeRestrictError, hcard]
  rw [sum_subcubesAt_eq_general hk z, sum_subcubesAt_eq_general hk z]
  set N : ℝ := ((Rigidity.Proofs.Multiscale.centers m z k).card : ℝ) with hN
  have hterm : ∀ j ∈ Rigidity.Proofs.Multiscale.cube (m - k) z,
      ∑ i : Fin d, ((((3 : ℝ) ^ k) ^ d)⁻¹ *
        Rigidity.Proofs.Multiscale.gradSum (Rigidity.Proofs.Multiscale.cube k j) w i - ξ i) ^ 2 ≤
        3 * ∑ i : Fin d, ((latticeEdgePairing (⟨k, j⟩ : TriadicCube d).toIntegerCube.vertices
            (fun _ => Pi.single i 1) (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
              (partitionAnchor (openEdges a) x)) -
          cubeCoarsePairing (openEdges a) ⟨k, j⟩ (Pi.single i 1) (envCubeMuMinimizer a ⟨k, j⟩ q)) /
            (⟨k, j⟩ : TriadicCube d).latticeVolume) ^ 2 +
        3 * ∑ i : Fin d, (envCubeMuGradAvg a ⟨k, j⟩ q i - c i) ^ 2 +
        3 * ∑ i : Fin d, (c i - ξ i) ^ 2 := by
    intro j _
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hvol : (⟨k, j⟩ : TriadicCube d).latticeVolume = ((3 : ℝ) ^ k) ^ d := rfl
    have hG : Rigidity.Proofs.Multiscale.gradSum (Rigidity.Proofs.Multiscale.cube k j) w i =
        latticeEdgePairing (⟨k, j⟩ : TriadicCube d).toIntegerCube.vertices
          (fun _ => Pi.single i 1) w := gradSum_eq_latticeEdgePairing _ w i
    have e : (((3 : ℝ) ^ k) ^ d)⁻¹ *
        Rigidity.Proofs.Multiscale.gradSum (Rigidity.Proofs.Multiscale.cube k j) w i - ξ i =
        (latticeEdgePairing (⟨k, j⟩ : TriadicCube d).toIntegerCube.vertices
            (fun _ => Pi.single i 1) w -
          cubeCoarsePairing (openEdges a) ⟨k, j⟩ (Pi.single i 1) (envCubeMuMinimizer a ⟨k, j⟩ q)) /
            (⟨k, j⟩ : TriadicCube d).latticeVolume +
        (envCubeMuGradAvg a ⟨k, j⟩ q i - c i) + (c i - ξ i) := by
      rw [envCubeMuGradAvg, hvol, hG]
      have : (0 : ℝ) < ((3 : ℝ) ^ k) ^ d := by positivity
      field_simp
      ring
    rw [e]
    exact add_add_sq_le_three_mul _ _ _
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const] at hsum
  have hcube : ((Rigidity.Proofs.Multiscale.cube (m - k) z).card : ℝ) = N := by
    rw [hN, Rigidity.Proofs.Multiscale.card_centers hk, Rigidity.Proofs.Multiscale.card_cube]
  rw [nsmul_eq_mul, hcube] at hsum
  exact inv_mul_le_of_le_three_mul hc hsum

/-- **The pointwise bound of the proof of Lemma 5.8 for `μ`**: the multiscale Poincaré inequality
for the coarsened minimizer of `μ(□_m, q)`, with the subcube averages split as in (5.36) of
Armstrong and Dario around arbitrary vectors `c_k`. -/
theorem exists_envCubeMuFlatness_le_pointwise :
    ∃ CM : ℝ, 0 ≤ CM ∧ ∀ (m n₀ : ℕ), (m : ℝ) / 2 ≤ n₀ → n₀ ≤ m →
      ∀ (a : Environment d lam) (q ξ : Fin d → ℝ) (c : ℕ → Fin d → ℝ),
      cubeFlatnessError ⟨m, 0⟩ (fun x => cubeExtend (openEdges a) ⟨m, 0⟩
          (envCubeMuMinimizer a ⟨m, 0⟩ q) (partitionAnchor (openEdges a) x)) ξ ≤
        (CM * (3 : ℝ) ^ (2 * n₀)) * cubeCoarseEnergy (openEdges a) ⟨m, 0⟩
          (envCubeMuMinimizer a ⟨m, 0⟩ q) +
        ∑ k ∈ Finset.Ico n₀ m, (3 * CM * (3 : ℝ) ^ m * (3 : ℝ) ^ k) *
          (envCubeMuRestrictError a ⟨m, 0⟩ k q +
            (((⟨m, 0⟩ : TriadicCube d).subcubesAt k).card : ℝ)⁻¹ *
              ∑ V ∈ (⟨m, 0⟩ : TriadicCube d).subcubesAt k, ∑ j : Fin d,
                (envCubeMuGradAvg a V q j - c k j) ^ 2) +
        (CM * (3 : ℝ) ^ (2 * n₀) * ∑ i, ξ i ^ 2 +
          ∑ k ∈ Finset.Ico n₀ m, CM * (3 : ℝ) ^ m * (3 : ℝ) ^ k *
            (3 * ∑ j : Fin d, (c k j - ξ j) ^ 2 + (((3 : ℝ) ^ k) ^ 2)⁻¹ * ∑ i, ξ i ^ 2)) := by
  obtain ⟨CM, hCM, hM⟩ := exists_cubeFlatness_le_multiscale (d := d)
  refine ⟨CM, hCM, fun m n₀ hn₀2 hn₀m a q ξ c => ?_⟩
  set U : TriadicCube d := ⟨m, 0⟩ with hU
  set s := Finset.Ico n₀ m with hs
  set Ξ := ∑ i, ξ i ^ 2 with hΞ
  set E : ℝ := cubeCoarseEnergy (openEdges a) U (envCubeMuMinimizer a U q) with hE
  set A : ℕ → ℝ := fun k => envCubeMuRestrictError a U k q with hAdef
  set B : ℕ → ℝ := fun k =>
    (((U.subcubesAt k).card : ℝ))⁻¹ * ∑ V ∈ U.subcubesAt k, ∑ j : Fin d,
      (envCubeMuGradAvg a V q j - c k j) ^ 2 with hBdef
  set Cc : ℕ → ℝ := fun k => ∑ j : Fin d, (c k j - ξ j) ^ 2 with hCc
  change cubeFlatnessError U (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
        (partitionAnchor (openEdges a) x)) ξ ≤
      (CM * (3 : ℝ) ^ (2 * n₀)) * E + ∑ k ∈ s, (3 * CM * (3 : ℝ) ^ m * (3 : ℝ) ^ k) *
        (A k + B k) +
      (CM * (3 : ℝ) ^ (2 * n₀) * Ξ + ∑ k ∈ s, CM * (3 : ℝ) ^ m * (3 : ℝ) ^ k *
        (3 * Cc k + (((3 : ℝ) ^ k) ^ 2)⁻¹ * Ξ))
  have hvol : U.latticeVolume =
      ((Rigidity.Proofs.Multiscale.cube m (0 : Vertex d)).card : ℝ) := by
    rw [show Rigidity.Proofs.Multiscale.cube m (0 : Vertex d) = U.toIntegerCube.vertices from rfl,
      U.card_toIntegerCube_vertices]
  set w : Vertex d → ℝ := fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
    (partitionAnchor (openEdges a) x)
    with hw
  have h1 := hM m n₀ hn₀2 hn₀m 0 w ξ
  have hflat : cubeFlatnessError U w ξ =
      ((Rigidity.Proofs.Multiscale.cube m (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ x ∈ Rigidity.Proofs.Multiscale.cube m (0 : Vertex d),
        (w x - Rigidity.Proofs.Multiscale.affineFun ξ x -
          Rigidity.Proofs.Multiscale.finsetMean (Rigidity.Proofs.Multiscale.cube m (0 : Vertex d))
            (fun y => w y - Rigidity.Proofs.Multiscale.affineFun ξ y)) ^ 2 := by
    rw [cubeFlatnessError, hvol]
    rfl
  have hEω : ((Rigidity.Proofs.Multiscale.cube m (0 : Vertex d)).card : ℝ)⁻¹ *
      ∑ x ∈ Rigidity.Proofs.Multiscale.cube m (0 : Vertex d),
        Rigidity.Proofs.Multiscale.gradNormSq (Rigidity.Proofs.Multiscale.cube m (0 : Vertex d))
          w x = E := by
    simp only [hE, cubeCoarseEnergy, hvol]
    rfl
  rw [hflat]
  rw [hEω, ← hΞ] at h1
  refine h1.trans ?_
  have hk : ∀ k ∈ s, (3 : ℝ) ^ k *
      (((Rigidity.Proofs.Multiscale.centers m (0 : Vertex d) k).card : ℝ)⁻¹ *
        ∑ y ∈ Rigidity.Proofs.Multiscale.centers m (0 : Vertex d) k, ∑ j : Fin d,
          ((((3 : ℝ) ^ k) ^ d)⁻¹ * Rigidity.Proofs.Multiscale.gradSum
            (Rigidity.Proofs.Multiscale.subcube k y) w j - ξ j) ^ 2 +
        (((3 : ℝ) ^ k) ^ 2)⁻¹ * Ξ) ≤
      3 * (3 : ℝ) ^ k * (A k + B k) + (3 : ℝ) ^ k * (3 * Cc k + (((3 : ℝ) ^ k) ^ 2)⁻¹ * Ξ) := by
    intro k hks
    have hkm : k ≤ m := (Finset.mem_Ico.1 hks).2.le
    have h2 := sum_centers_coarsen_envMu_le (a := a) hkm 0 q ξ (c k)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 ^ k by positivity)
    nlinarith
  have hsum := Finset.sum_le_sum hk
  have hsum' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ CM * (3 : ℝ) ^ m by positivity)
  rw [Finset.mul_sum, Finset.mul_sum] at hsum'
  have e1 : ∑ i ∈ s, CM * (3 : ℝ) ^ m * (3 * (3 : ℝ) ^ i * (A i + B i) +
      (3 : ℝ) ^ i * (3 * Cc i + (((3 : ℝ) ^ i) ^ 2)⁻¹ * Ξ)) =
      ∑ k ∈ s, (3 * CM * (3 : ℝ) ^ m * (3 : ℝ) ^ k) * (A k + B k) +
      ∑ k ∈ s, CM * (3 : ℝ) ^ m * (3 : ℝ) ^ k * (3 * Cc k + (((3 : ℝ) ^ k) ^ 2)⁻¹ * Ξ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1] at hsum'
  have hE0 : 0 ≤ E := cubeCoarseEnergy_nonneg U (envCubeMuMinimizer a U q)
  have e3 : CM * (3 : ℝ) ^ (2 * n₀) * (E + Ξ) =
      CM * (3 : ℝ) ^ (2 * n₀) * E + CM * (3 : ℝ) ^ (2 * n₀) * Ξ := by ring
  have e2 : CM * (3 : ℝ) ^ m * ∑ k ∈ s, (3 : ℝ) ^ k *
      (((Rigidity.Proofs.Multiscale.centers m (0 : Vertex d) k).card : ℝ)⁻¹ *
        ∑ y ∈ Rigidity.Proofs.Multiscale.centers m (0 : Vertex d) k, ∑ j : Fin d,
          ((((3 : ℝ) ^ k) ^ d)⁻¹ * Rigidity.Proofs.Multiscale.gradSum
            (Rigidity.Proofs.Multiscale.subcube k y) w j - ξ j) ^ 2 +
        (((3 : ℝ) ^ k) ^ 2)⁻¹ * Ξ) =
      ∑ i ∈ s, CM * (3 : ℝ) ^ m * ((3 : ℝ) ^ i *
        (((Rigidity.Proofs.Multiscale.centers m (0 : Vertex d) i).card : ℝ)⁻¹ *
          ∑ y ∈ Rigidity.Proofs.Multiscale.centers m (0 : Vertex d) i, ∑ j : Fin d,
            ((((3 : ℝ) ^ i) ^ d)⁻¹ * Rigidity.Proofs.Multiscale.gradSum
              (Rigidity.Proofs.Multiscale.subcube i y) w j - ξ j) ^ 2 +
          (((3 : ℝ) ^ i) ^ 2)⁻¹ * Ξ)) := by
    rw [Finset.mul_sum]
  linarith

/-- **The matrices `ā_{□_n}⁻¹` are uniformly bounded, uniformly in the law** (display (5.22), used
in Lemma 5.8): `K_A` is chosen before `P₀`. -/
theorem exists_abs_envCubeAhomInvFinite_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ KA : ℝ, 0 ≤ KA ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (m : ℕ) (i j : Fin d), |envCubeAhomInvFinite h m i j| ≤ KA := by
  obtain ⟨C, hC, hsub⟩ := exists_abs_envCubeAhomInvFinite_sub_le_unif hd hpc
  obtain ⟨A₀, hA₀⟩ := abs_envCubeAhomInvFinite_zero_le_unif hd hpc
  obtain ⟨T₀, hT₀⟩ := envCubeTau_sum_le_unif hd hpc
  set T : ℝ := max T₀ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  set A0 : ℝ := max A₀ 0 with hA0
  have hA00 : 0 ≤ A0 := le_max_right _ _
  refine ⟨A0 + C * (T + 1), by positivity, fun P₀ h hp m i j => ?_⟩
  subst hp
  have hsub := hsub P₀ h rfl
  have h1 := hsub 0 m (Nat.zero_le m) i j
  have hsum : ∑ k ∈ Finset.Ico 0 m, envCubeTau h k ≤ T := by
    rw [← Finset.range_eq_Ico]
    exact (hT₀ P₀ h rfl m).trans (le_max_left _ _)
  have h3 : 1 / √(√((3 : ℝ) ^ 0)) = 1 := by simp
  rw [h3] at h1
  have hij : |envCubeAhomInvFinite h 0 i j| ≤ A0 := (hA₀ P₀ h rfl i j).trans (le_max_left _ _)
  calc |envCubeAhomInvFinite h m i j|
      ≤ |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h 0 i j| +
          |envCubeAhomInvFinite h 0 i j| := by
        have := abs_sub_abs_le_abs_sub (envCubeAhomInvFinite h m i j)
          (envCubeAhomInvFinite h 0 i j)
        linarith
    _ ≤ C * (T + 1) + A0 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC)) hij
    _ = A0 + C * (T + 1) := by ring

/-- **The matrices `ā_{□_n}⁻¹` are uniformly bounded.** -/
theorem exists_abs_envCubeAhomInvFinite_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ KA : ℝ, 0 ≤ KA ∧ ∀ (m : ℕ) (i j : Fin d), |envCubeAhomInvFinite h m i j| ≤ KA := by
  obtain ⟨KA, hKA, H⟩ :=
    exists_abs_envCubeAhomInvFinite_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨KA, hKA, H P₀ h rfl⟩

/-- **The rate of `ā_{□_k}⁻¹ q - ā_{□_n}⁻¹ q`, uniformly** (display (5.24), used in Lemma 5.8): `C`
is chosen before `P₀`. -/
theorem exists_sum_sq_envCubeAhomInvFinite_mulVec_sub_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (k n : ℕ), k ≤ n → ∀ q : Fin d → ℝ,
      ∑ i, ((envCubeAhomInvFinite h k *ᵥ q) i - (envCubeAhomInvFinite h n *ᵥ q) i) ^ 2 ≤
        C * (∑ i, q i ^ 2) * (∑ l ∈ Finset.Ico k (n + 1), envCubeTau h l +
          (3 : ℝ) ^ (-(k : ℝ) / 4)) := by
  obtain ⟨CA, hCA, hsub⟩ := exists_abs_envCubeAhomInvFinite_sub_le_unif hd hpc
  obtain ⟨T₀, hT₀⟩ := envCubeTau_sum_le_unif hd hpc
  set T : ℝ := max T₀ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  refine ⟨d ^ 2 * CA ^ 2 * (T + 1), by positivity, fun P₀ h hp k n hkn q => ?_⟩
  subst hp
  have hsub := hsub P₀ h rfl
  set R := ∑ l ∈ Finset.Ico k n, envCubeTau h l + 1 / √(√((3 : ℝ) ^ k)) with hR
  set T' := ∑ l ∈ Finset.Ico k (n + 1), envCubeTau h l + (3 : ℝ) ^ (-(k : ℝ) / 4) with hT'
  have hR0 : 0 ≤ R :=
    add_nonneg (Finset.sum_nonneg fun l _ => envCubeTau_nonneg h l) (by positivity)
  have hRT' : R ≤ T' := by
    rw [hR, hT', ← three_rpow_neg_div_four_eq]
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (Nat.le_succ n)) fun l _ _ => envCubeTau_nonneg h l) le_rfl
  have hRT : R ≤ T + 1 := by
    have h1 : ∑ l ∈ Finset.Ico k n, envCubeTau h l ≤ T := by
      have hsub' : Finset.Ico k n ⊆ Finset.range n := fun l hl => by
        simp only [Finset.mem_Ico] at hl
        simp only [Finset.mem_range]
        omega
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub' fun l _ _ =>
        envCubeTau_nonneg h l).trans (hT₀ P₀ h rfl n)).trans (le_max_left _ _)
    have h2 : 1 / √(√((3 : ℝ) ^ k)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ √((3 : ℝ) ^ k) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
      exact Real.one_le_sqrt.2 this
    linarith
  set Q := ∑ i, |q i| with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hentry : ∀ i, |(envCubeAhomInvFinite h k *ᵥ q) i - (envCubeAhomInvFinite h n *ᵥ q) i| ≤
      CA * R * Q := by
    intro i
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul, abs_mul]
    have := hsub k n hkn i j
    rw [abs_sub_comm] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hsq : ∑ i, ((envCubeAhomInvFinite h k *ᵥ q) i - (envCubeAhomInvFinite h n *ᵥ q) i) ^ 2 ≤
      d * (CA * R * Q) ^ 2 := by
    calc _ ≤ ∑ _i : Fin d, (CA * R * Q) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry i) 2
      _ = d * (CA * R * Q) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ2 : Q ^ 2 ≤ d * ∑ i, q i ^ 2 := sq_sum_abs_le_card_mul q
  refine hsq.trans ?_
  have hR2 : R ^ 2 ≤ (T + 1) * T' := by
    calc R ^ 2 = R * R := sq R
      _ ≤ (T + 1) * T' := mul_le_mul hRT hRT' hR0 (by positivity)
  calc (d : ℝ) * (CA * R * Q) ^ 2 = d * CA ^ 2 * R ^ 2 * Q ^ 2 := by ring
    _ ≤ d * CA ^ 2 * ((T + 1) * T') * (d * ∑ i, q i ^ 2) := by
        have hT'0 : 0 ≤ T' := le_trans hR0 hRT'
        exact mul_le_mul (mul_le_mul_of_nonneg_left hR2 (by positivity)) hQ2 (sq_nonneg _)
          (by positivity)
    _ = d ^ 2 * CA ^ 2 * (T + 1) * (∑ i, q i ^ 2) * T' := by ring

/-- **The rate of `ā_{□_k}⁻¹ q - ā_{□_n}⁻¹ q`**: for `k ≤ n`,
`|ā_{□_k}⁻¹ q - ā_{□_n}⁻¹ q|² ≤ C |q|² (∑_{l=k}^{n} τ_l + 3^{-k/4})`. -/
theorem exists_sum_sq_envCubeAhomInvFinite_mulVec_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), k ≤ n → ∀ q : Fin d → ℝ,
      ∑ i, ((envCubeAhomInvFinite h k *ᵥ q) i - (envCubeAhomInvFinite h n *ᵥ q) i) ^ 2 ≤
        C * (∑ i, q i ^ 2) * (∑ l ∈ Finset.Ico k (n + 1), envCubeTau h l +
          (3 : ℝ) ^ (-(k : ℝ) / 4)) := by
  obtain ⟨C, hC, H⟩ :=
    exists_sum_sq_envCubeAhomInvFinite_mulVec_sub_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
