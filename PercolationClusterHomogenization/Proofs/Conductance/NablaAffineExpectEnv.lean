import PercolationClusterHomogenization.Proofs.Conductance.NablaAffineMomentsEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralNablaAffineExpect

/-!
# Display (4.26) of Armstrong and Dario in `L²` with conductances: the expectation

The weighted version of `Proofs/Cluster/GeneralNablaAffineExpect.lean`. With `L = 3^n` the side of a
cube `U` of scale `n`, the pointwise majorant `sum_sq_envCubeNuGradAvg_sub_le` of
`NablaAffineMomentsEnv.lean` is integrated under the environment law. The partition sizes are
functions of the occupied edges, so their expectations are those under the bond law
(`integral_comp_openEdges`, `integrable_comp_openEdges`), and the moment bounds of the unit file
(`exists_integral_faceSizeSqSum_le`, `exists_integral_sum_margin_le`,
`exists_integral_sum_stoppingSize_pow_le`) are used as they are. This gives

`E[∑ⱼ (|U|⁻¹ ⟨eⱼ, ∇[v(·, U, ξ)]_𝒫⟩_U - ξⱼ)²] ≤ C |ξ|₁² 3^{-n}`

(`exists_lintegral_envCubeNuGradAvg_sub_le`) with `v = envCubeNuSolution`. The only change of the
constants is the margin coefficient: `C = 3 d (1 + 2 d C₁ + G C₂) + C₃` with `G = 16 d² 3^d λ⁻¹`,
in place of the unit `G = 4 · 9^d d` (`nablaAffineEnv_arith` has `G` as a parameter).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The arithmetic of the expectation of display (4.26), with the margin coefficient `G` as a
parameter. -/
theorem nablaAffineEnv_arith {Ξ L C₁ C₂ C₃ G : ℝ} {k : ℕ} (hL : 1 ≤ L) (hC₁ : 0 ≤ C₁)
    (hC₃ : 0 ≤ C₃) :
    Ξ ^ 2 * (3 * (k + 1 : ℕ) * (1 / L ^ 2 +
        2 * (k + 1 : ℕ) * L ^ k * (C₁ * L ^ k) / (L ^ (k + 1)) ^ 2 +
        G * (C₂ * L ^ k) / L ^ (k + 1))) +
      Ξ ^ 2 * ((C₃ * L ^ (k + 1)) / (3 * L) ^ (k + 1 + 1)) ≤
      (3 * (k + 1 : ℕ) * (1 + 2 * (k + 1 : ℕ) * C₁ + G * C₂) + C₃) * Ξ ^ 2 / L := by
  have hL0 : 0 < L := by linarith
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have e1 : 1 / L ^ 2 ≤ 1 / L := one_div_le_one_div_of_le hL0 (by nlinarith)
  have e2 : 2 * K * L ^ k * (C₁ * L ^ k) / (L ^ (k + 1)) ^ 2 = 2 * K * C₁ / L ^ 2 := by
    field_simp
    ring
  have e2' : 2 * K * C₁ / L ^ 2 ≤ 2 * K * C₁ / L :=
    div_le_div_of_nonneg_left (by positivity) hL0 (by nlinarith)
  have e3 : G * (C₂ * L ^ k) / L ^ (k + 1) = G * C₂ / L := by
    field_simp
    ring
  have e4 : C₃ * L ^ (k + 1) / (3 * L) ^ (k + 1 + 1) ≤ C₃ / L := by
    rw [div_le_div_iff₀ (by positivity) hL0]
    have h3 : (1 : ℝ) ≤ 3 ^ (k + 1 + 1) := one_le_pow₀ (by norm_num)
    have hp : L ^ (k + 1) * L = L ^ (k + 1 + 1) := (pow_succ L (k + 1)).symm
    have hpos : 0 ≤ C₃ * L ^ (k + 1 + 1) := by positivity
    calc C₃ * L ^ (k + 1) * L = C₃ * L ^ (k + 1 + 1) := by rw [mul_assoc, hp]
      _ ≤ C₃ * L ^ (k + 1 + 1) * 3 ^ (k + 1 + 1) := le_mul_of_one_le_right hpos h3
      _ = C₃ * (3 * L) ^ (k + 1 + 1) := by rw [mul_pow]; ring
  have hsum : 1 / L ^ 2 + 2 * K * L ^ k * (C₁ * L ^ k) / (L ^ (k + 1)) ^ 2 +
      G * (C₂ * L ^ k) / L ^ (k + 1) ≤ (1 + 2 * K * C₁ + G * C₂) / L := by
    rw [e2, e3]
    have : (1 + 2 * K * C₁ + G * C₂) / L = 1 / L + 2 * K * C₁ / L + G * C₂ / L := by ring
    linarith
  have hΞ2 : 0 ≤ Ξ ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ Ξ ^ 2 * (3 * K) by positivity)
  have h2 := mul_le_mul_of_nonneg_left e4 hΞ2
  have e : (3 * K * (1 + 2 * K * C₁ + G * C₂) + C₃) * Ξ ^ 2 / L =
      Ξ ^ 2 * (3 * K) * ((1 + 2 * K * C₁ + G * C₂) / L) + Ξ ^ 2 * (C₃ / L) := by
    ring
  rw [e]
  nlinarith

/-- **Display (4.26) in `L²(P)`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeNuGradAvg_sub_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (ξ : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (∑ j, (cubeCoarsePairing (openEdges a) U (Pi.single j 1)
          (envCubeNuSolution a U ξ) / U.latticeVolume - ξ j) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |ξ i|) ^ 2 / 3 ^ U.scale) := by
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C₁, hC₁, hFS⟩ := exists_integral_faceSizeSqSum_le hd hpc
  obtain ⟨C₂, hC₂, hmar⟩ := exists_integral_sum_margin_le hd hpc
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  set C₃ : ℝ := 2 * ((d + 1).factorial : ℝ) * θ ^ (d + 1) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set G : ℝ := 16 * d ^ 2 * 3 ^ d * (lam : ℝ)⁻¹ with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨3 * d * (1 + 2 * d * C₁ + G * C₂) + C₃, by positivity, fun P₀ h hp U ξ => ?_⟩
  subst hp
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set Ξ := ∑ i, |ξ i| with hΞ
  set L : ℝ := (3 : ℝ) ^ U.scale with hL
  have hL1 : (1 : ℝ) ≤ L := one_le_pow₀ (by norm_num)
  have hsize : (U.toIntegerCube.size : ℝ) = L := U.cast_size_toIntegerCube
  have hvol : U.latticeVolume = L ^ d := by rw [U.latticeVolume_eq_size_pow, hsize]
  set A : ℝ := Ξ ^ 2 * (3 * d * (1 / L ^ 2)) with hA
  set B : ℝ := Ξ ^ 2 * (3 * d * (2 * d * L ^ (d - 1) / (L ^ d) ^ 2)) with hB
  set D : ℝ := Ξ ^ 2 * (3 * d * (G / L ^ d)) with hD
  set E : ℝ := Ξ ^ 2 / (3 * L) ^ (d + 1) with hE
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hE0 : 0 ≤ E := by positivity
  set S : Configuration d → ℝ := fun ω => ∑ x ∈ U.toIntegerCube.vertices,
    TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x ^ (d + 1) with hS
  have hGeq : ∀ a : Environment d lam, (∑ i, |ξ i|) ^ 2 * (3 * d * (1 / ((3 : ℝ) ^ U.scale) ^ 2 +
      2 * d * (U.toIntegerCube.size : ℝ) ^ (d - 1) * faceSizeSqSum (openEdges a) U /
        U.latticeVolume ^ 2 +
      16 * d ^ 2 * 3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume) +
      S (openEdges a) / (3 * 3 ^ U.scale) ^ (d + 1)) =
      A + B * faceSizeSqSum (openEdges a) U + D * marginSizeSum (openEdges a) U +
        E * S (openEdges a) := fun a => by
    rw [hsize, hvol, ← hL, ← hΞ]
    simp only [hA, hB, hD, hE, hG]
    ring
  have hpoint : ∀ᵐ a ∂μ, ENNReal.ofReal (∑ j, (cubeCoarsePairing (openEdges a) U (Pi.single j 1)
      (envCubeNuSolution a U ξ) / U.latticeVolume - ξ j) ^ 2) ≤
      ENNReal.ofReal (A + B * faceSizeSqSum (openEdges a) U + D * marginSizeSum (openEdges a) U +
        E * S (openEdges a)) := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a hPa
    rw [← hGeq a]
    exact ENNReal.ofReal_le_ofReal (sum_sq_envCubeNuGradAvg_sub_le hd0 hPa U ξ)
  obtain ⟨hFSi0, hFSb0⟩ := hFS U
  obtain ⟨hMi0, hMb0⟩ := hmar U
  obtain ⟨hSi0, hSb0⟩ := hmom (d + 1) U.toIntegerCube.vertices
  have hFSi : Integrable (fun a : Environment d lam => faceSizeSqSum (openEdges a) U) μ :=
    integrable_comp_openEdges h (g := fun ω => faceSizeSqSum ω U) hFSi0
  have hMi : Integrable (fun a : Environment d lam => marginSizeSum (openEdges a) U) μ :=
    integrable_comp_openEdges h (g := fun ω => marginSizeSum ω U) hMi0
  have hSi : Integrable (fun a : Environment d lam => S (openEdges a)) μ :=
    integrable_comp_openEdges h (g := S) hSi0
  have hFSb : ∫ a : Environment d lam, faceSizeSqSum (openEdges a) U ∂μ ≤
      C₁ * L ^ (d - 1) := by
    rw [integral_comp_openEdges h (g := fun ω => faceSizeSqSum ω U) hFSi0, ← hsize]
    exact hFSb0
  have hMb : ∫ a : Environment d lam, marginSizeSum (openEdges a) U ∂μ ≤ C₂ * L ^ (d - 1) := by
    rw [integral_comp_openEdges h (g := fun ω => marginSizeSum ω U) hMi0]
    exact hMb0
  have hSb : ∫ a : Environment d lam, S (openEdges a) ∂μ ≤ C₃ * L ^ d := by
    rw [integral_comp_openEdges h (g := S) hSi0]
    have h' := hSb0
    rw [U.card_toIntegerCube_vertices, hvol] at h'
    exact h'
  have hI1 : Integrable (fun a : Environment d lam => A + B * faceSizeSqSum (openEdges a) U) μ :=
    (integrable_const A).add (hFSi.const_mul B)
  have hI2 : Integrable (fun a : Environment d lam =>
      A + B * faceSizeSqSum (openEdges a) U + D * marginSizeSum (openEdges a) U) μ :=
    hI1.add (hMi.const_mul D)
  have hGi : Integrable (fun a : Environment d lam => A + B * faceSizeSqSum (openEdges a) U +
      D * marginSizeSum (openEdges a) U + E * S (openEdges a)) μ :=
    hI2.add (hSi.const_mul E)
  have hG0' : ∀ a : Environment d lam, 0 ≤ A + B * faceSizeSqSum (openEdges a) U +
      D * marginSizeSum (openEdges a) U + E * S (openEdges a) := fun a => by
    have := faceSizeSqSum_nonneg (openEdges a) U
    have := marginSizeSum_nonneg (openEdges a) U
    have : 0 ≤ S (openEdges a) :=
      Finset.sum_nonneg fun x _ => pow_nonneg (TriadicCube.stoppingSize_nonneg _ _) _
    have : 0 ≤ A := by positivity
    positivity
  have hint : ∫ a : Environment d lam, (A + B * faceSizeSqSum (openEdges a) U +
      D * marginSizeSum (openEdges a) U + E * S (openEdges a)) ∂μ =
      A + B * ∫ a : Environment d lam, faceSizeSqSum (openEdges a) U ∂μ +
        D * ∫ a : Environment d lam, marginSizeSum (openEdges a) U ∂μ +
        E * ∫ a : Environment d lam, S (openEdges a) ∂μ := by
    have e1 := integral_add hI2 (hSi.const_mul E)
    have e2 := integral_add hI1 (hMi.const_mul D)
    have e3 := integral_add (integrable_const A) (hFSi.const_mul B)
    rw [e1, e2, e3]
    simp only [integral_const_mul]
    simp
  have hbound : A + B * ∫ a : Environment d lam, faceSizeSqSum (openEdges a) U ∂μ +
      D * ∫ a : Environment d lam, marginSizeSum (openEdges a) U ∂μ +
      E * ∫ a : Environment d lam, S (openEdges a) ∂μ ≤
      A + B * (C₁ * L ^ (d - 1)) + D * (C₂ * L ^ (d - 1)) + E * (C₃ * L ^ d) := by
    have := mul_le_mul_of_nonneg_left hFSb hB0
    have := mul_le_mul_of_nonneg_left hMb hD0
    have := mul_le_mul_of_nonneg_left hSb hE0
    linarith
  have harith : A + B * (C₁ * L ^ (d - 1)) + D * (C₂ * L ^ (d - 1)) + E * (C₃ * L ^ d) ≤
      (3 * d * (1 + 2 * d * C₁ + G * C₂) + C₃) * Ξ ^ 2 / L := by
    have h' := nablaAffineEnv_arith (Ξ := Ξ) (C₂ := C₂) (G := G) (k := k) hL1 hC₁ hC₃0
    have hkd : (((k + 1 : ℕ)) : ℝ) = d := by rw [hk]
    rw [hkd] at h'
    have hd1 : d - 1 = k := by omega
    have e : A + B * (C₁ * L ^ (d - 1)) + D * (C₂ * L ^ (d - 1)) + E * (C₃ * L ^ d) =
        Ξ ^ 2 * (3 * d * (1 / L ^ 2 + 2 * d * L ^ k * (C₁ * L ^ k) / (L ^ (k + 1)) ^ 2 +
          G * (C₂ * L ^ k) / L ^ (k + 1))) +
        Ξ ^ 2 * ((C₃ * L ^ (k + 1)) / (3 * L) ^ (k + 1 + 1)) := by
      simp only [hA, hB, hD, hE]
      rw [hd1, hk]
      push_cast
      ring
    rw [e]
    exact h'
  calc ∫⁻ a, ENNReal.ofReal (∑ j, (cubeCoarsePairing (openEdges a) U (Pi.single j 1)
        (envCubeNuSolution a U ξ) / U.latticeVolume - ξ j) ^ 2) ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (A + B * faceSizeSqSum (openEdges a) U +
          D * marginSizeSum (openEdges a) U + E * S (openEdges a)) ∂μ :=
        lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ a, (A + B * faceSizeSqSum (openEdges a) U +
          D * marginSizeSum (openEdges a) U + E * S (openEdges a)) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0')).symm
    _ ≤ ENNReal.ofReal ((3 * d * (1 + 2 * d * C₁ + G * C₂) + C₃) * Ξ ^ 2 / 3 ^ U.scale) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hint]
        exact hbound.trans (harith.trans (le_of_eq (by rw [hL])))

/-- **Display (4.26) of Armstrong and Dario in `L²(P)` with conductances** (every dimension
`d ≥ 2`, supercritical): `E[∑ⱼ (|U|⁻¹ ⟨eⱼ, ∇[v(·, U, ξ)]_𝒫⟩_U - ξⱼ)²] ≤ C |ξ|₁² 3^{-n}` for every
cube `U` of scale `n`, under the environment law, with `v = envCubeNuSolution`. The constant is
`C = 3 d (1 + 2 d C₁ + 16 d² 3^d λ⁻¹ C₂) + C₃`; the unit statement has `4 · 9^d d` in place of
`16 d² 3^d λ⁻¹`. -/
theorem exists_lintegral_envCubeNuGradAvg_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : TriadicCube d) (ξ : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (∑ j, (cubeCoarsePairing (openEdges a) U (Pi.single j 1)
          (envCubeNuSolution a U ξ) / U.latticeVolume - ξ j) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |ξ i|) ^ 2 / 3 ^ U.scale) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeNuGradAvg_sub_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


end Rigidity.Conductance
