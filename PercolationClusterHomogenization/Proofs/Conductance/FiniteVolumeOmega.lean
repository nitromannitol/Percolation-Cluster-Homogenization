import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrix
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrixTwo
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefectUnifEnv

/-!
# The quantity `D_n` of Armstrong and Dario with conductances

The weighted analogue of the second half of `Proofs/Cluster/GeneralFiniteVolumeMatrix.lean`. On a
resolved cube the coarse pairing of the minimizer of `μ(U, q)` against `q'` is the polarization of
`-μ(U, ·)` (`cubeCoarsePairing_envCubeMuMinimizer_div`), so that `q' · ā_{□_n}⁻¹ q` is the
expected spatial average of the coarsened gradient of the minimizer (display (5.23),
`integral_cubeCoarsePairing_envCubeMuMinimizer`). From some scale on `ā_{□_n}⁻¹` is invertible
(`exists_envCubeAhomInvFinite_mul_envCubeAhomFinite`; `envCubeAhomFinite` is its inverse), and
`x ↦ E[-μ(□_n, x)] - ξ · x` is minimal at `x = ā_{□_n} ξ`
(`envCubeMuMean_envCubeAhomFinite_sub_le`). With

`D_n = ∑ᵢ (E[ν(□_n, eᵢ)] + E[-μ(□_n, ā_{□_n} eᵢ)] - eᵢ · ā_{□_n} eᵢ)` (`envCubeOmegaD`)

testing the minimum characterization at `n + 1` with `ā_{□_n} eᵢ` gives the one-step bound
`D_{n+1} ≤ D_n - ∑ᵢ J_n(eᵢ) - ∑ᵢ I_n(ā_{□_n} eᵢ)` (`envCubeOmegaD_succ_le`, Step 1 of the proof of
Lemma 5.10), with `I_n`, `J_n` the increments of `E[-μ]` and `E[ν]` (`TauIncrements`). The
statements are the unit ones with `(hd, hpc)` replaced by `h : SourceAssumptions d lam P₀` and
the objects replaced by the weighted ones; there are no new constants. The pure lemmas
`isUnit_det_of_le_sum_mul`, `sum_single_mul_eq` and `IsSlopeQuadratic.add_sub_sub_eq` are reused
from the unit file.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- On a resolved cube, the coarse pairing of the minimizer of `μ(U, q)` against `q'` is the
polarization of `-μ(U, ·)`: `|U|⁻¹ ⟨q', ∇[u(·, U, q)]_𝒫⟩ = -(μ(U, q + q') - μ(U, q) - μ(U, q'))`,
with conductances. -/
theorem cubeCoarsePairing_envCubeMuMinimizer_div (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q q' : Fin d → ℝ) :
    cubeCoarsePairing (openEdges a) U q' (envCubeMuMinimizer a U q) / U.latticeVolume =
      -(envCubeMu a U (q + q') - envCubeMu a U q - envCubeMu a U q') := by
  obtain ⟨hu, hvu⟩ := envCubeMuMinimizer_spec hd hP hU q
  obtain ⟨hv, hvv⟩ := envCubeMuMinimizer_spec hd hP hU q'
  set u := envCubeMuMinimizer a U q
  set v := envCubeMuMinimizer a U q'
  have hvol := U.latticeVolume_pos
  have h1 : envCubeMu a U q =
      -(envForm a (crossingClusterVertices (openEdges a) U) u u / 2) / U.latticeVolume :=
    envCubeMu_eq_of_forall_envForm_eq hd hP hU hu hvu
  have h2 : envCubeMu a U q' =
      -(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) / U.latticeVolume :=
    envCubeMu_eq_of_forall_envForm_eq hd hP hU hv hvv
  have h3 : envCubeMu a U (q + q') =
      -(envForm a (crossingClusterVertices (openEdges a) U) (u + v) (u + v) / 2) /
        U.latticeVolume := by
    refine envCubeMu_eq_of_forall_envForm_eq hd hP hU (Submodule.add_mem _ hu hv) fun w hw => ?_
    rw [map_add, hvu w hw, hvv w hw]
    have hh := cubeCoarsePairing_smul_add_smul (ω := openEdges a) (U := U) q q' 1 1 w
    simp only [one_smul, one_mul] at hh
    rw [hh]
  have h4 : cubeCoarsePairing (openEdges a) U q' u =
      envForm a (crossingClusterVertices (openEdges a) U) u v := (hvv u hu).symm
  rw [h1, h2, h3, h4]
  simp only [map_add, LinearMap.add_apply]
  rw [envForm_symm a (crossingClusterVertices (openEdges a) U) v u]
  field_simp
  ring

/-- **Display (5.23)** (with conductances): `q' · ā_{□_n}⁻¹ q` is the expected spatial
average `E[|□_n|⁻¹ ⟨q', ∇[u(·, □_n, q)]_𝒫⟩]` of the coarsened gradient of the minimizer of
`μ(□_n, q)` (on the event that the partition exists and resolves `□_n`). -/
theorem integral_cubeCoarsePairing_envCubeMuMinimizer [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (q q' : Fin d → ℝ) :
    ∫ a, (if PartitionEvent (openEdges a) ∧
        PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
        cubeCoarsePairing (openEdges a) ⟨n, 0⟩ q' (envCubeMuMinimizer a ⟨n, 0⟩ q) /
          (⟨n, 0⟩ : TriadicCube d).latticeVolume else 0) ∂(environmentLaw d lam P₀ h.carried) =
      ∑ i, q' i * (envCubeAhomInvFinite h n *ᵥ q) i := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set f : (Fin d → ℝ) → Environment d lam → ℝ := fun η a =>
    if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d)
      then -envCubeMu a ⟨n, 0⟩ η else 0 with hf
  have hint : ∀ η, Integrable (f η) (environmentLaw d lam P₀ h.carried) := fun η =>
    integrable_neg_envCubeMu_indicator h _ η
  have hpt : ∀ a, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
      cubeCoarsePairing (openEdges a) ⟨n, 0⟩ q' (envCubeMuMinimizer a ⟨n, 0⟩ q) /
        (⟨n, 0⟩ : TriadicCube d).latticeVolume else 0) = f (q + q') a - f q a - f q' a := by
    intro a
    simp only [hf]
    split_ifs with hc
    · rw [cubeCoarsePairing_envCubeMuMinimizer_div hd0 hc.1 hc.2]
      ring
    · ring
  have h12 : Integrable (fun a => f (q + q') a - f q a) (environmentLaw d lam P₀ h.carried) :=
    (hint _).sub (hint _)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_sub h12 (hint _),
    integral_sub (hint _) (hint _)]
  have hM : ∀ η, ∫ a, f η a ∂(environmentLaw d lam P₀ h.carried) = envCubeMuMean h n η :=
    fun η => (envCubeMuMean_eq_integral h n η).symm
  rw [hM, hM, hM, (isSlopeQuadratic_envCubeMuMean h n).add_sub_sub_eq]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, envCubeAhomInvFinite]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [slopePolar_comm]
    ring

/-- **The matrix `ā_{□_n}`**: the inverse of `ā_{□_n}⁻¹`. -/
noncomputable def envCubeAhomFinite [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (envCubeAhomInvFinite h n)⁻¹

/-- **Invertibility of `ā_{□_n}⁻¹` from some scale on**: `ā_{□_n}⁻¹ ā_{□_n} = 1`. -/
theorem exists_envCubeAhomInvFinite_mul_envCubeAhomFinite [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ N : ℕ, ∀ n, N ≤ n → envCubeAhomInvFinite h n * envCubeAhomFinite h n = 1 ∧
      envCubeAhomFinite h n * envCubeAhomInvFinite h n = 1 := by
  obtain ⟨c, C, hc, -, N, hN⟩ := exists_envCubeAhomInvFinite_bounds h
  refine ⟨N, fun n hn => ?_⟩
  have hdet : IsUnit (envCubeAhomInvFinite h n).det := by
    refine isUnit_det_of_le_sum_mul (c := 2 * c) (by positivity) fun q => ?_
    have := (hN n hn q).1
    linarith
  exact ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩

/-- **The minimum characterization of `ā_{□_n} ξ`**: when `ā_{□_n}⁻¹ ā_{□_n} = 1`, the function
`x ↦ E[-μ(□_n, x)] - ξ · x` is minimal at `x = ā_{□_n} ξ`. -/
theorem envCubeMuMean_envCubeAhomFinite_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {n : ℕ}
    (hinv : envCubeAhomInvFinite h n * envCubeAhomFinite h n = 1) (ξ x : Fin d → ℝ) :
    envCubeMuMean h n (envCubeAhomFinite h n *ᵥ ξ) - ∑ i, ξ i * (envCubeAhomFinite h n *ᵥ ξ) i ≤
      envCubeMuMean h n x - ∑ i, ξ i * x i := by
  set y := envCubeAhomFinite h n *ᵥ ξ with hy
  set w := x - y with hw
  have hx : x = y + w := by rw [hw]; abel
  have hBy : envCubeAhomInvFinite h n *ᵥ y = ξ := by
    rw [hy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hpol := (isSlopeQuadratic_envCubeMuMean h n).add_sub_sub_eq y w
  have hP : ∑ i, ∑ j, y i * w j * slopePolar (envCubeMuMean h n) i j = ∑ j, ξ j * w j := by
    rw [← hBy, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, envCubeAhomInvFinite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slopePolar_comm]
    ring
  have hw0 : 0 ≤ envCubeMuMean h n w := ENNReal.toReal_nonneg
  have hξx : ∑ i, ξ i * x i = ∑ i, ξ i * y i + ∑ i, ξ i * w i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hx, Pi.add_apply]; ring
  rw [hξx, hx]
  linarith

/-- The quantity `D_n = ∑ᵢ (E[ν(□_n, eᵢ)] + E[-μ(□_n, ā_{□_n} eᵢ)] - eᵢ · ā_{□_n} eᵢ)` of Armstrong
and Dario (proof of Lemma 5.10), with
conductances. -/
noncomputable def envCubeOmegaD [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) : ℝ :=
  ∑ i : Fin d, (envCubeNuMean h n (Pi.single i 1) +
    envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
    (envCubeAhomFinite h n *ᵥ Pi.single i 1) i)

/-- **Step 1 of the proof of Lemma 5.10, first part**: when
`ā_{□_{n+1}}⁻¹` is invertible, testing the minimum characterization of `ā_{□_{n+1}} eᵢ` with
`ā_{□_n} eᵢ` gives `D_{n+1} ≤ D_n - ∑ᵢ J_n(eᵢ) - ∑ᵢ I_n(ā_{□_n} eᵢ)`, with `I_n`, `J_n` the
increments of `E[-μ]` and `E[ν]`. -/
theorem envCubeOmegaD_succ_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {n : ℕ}
    (hinv : envCubeAhomInvFinite h (n + 1) * envCubeAhomFinite h (n + 1) = 1) :
    envCubeOmegaD h (n + 1) ≤ envCubeOmegaD h n -
      ∑ i : Fin d, envCubeNuIncrement h n (Pi.single i 1) -
      ∑ i : Fin d, envCubeMuIncrement h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) := by
  have hmin : ∀ i : Fin d,
      envCubeMuMean h (n + 1) (envCubeAhomFinite h (n + 1) *ᵥ Pi.single i 1) -
        (envCubeAhomFinite h (n + 1) *ᵥ Pi.single i 1) i ≤
      envCubeMuMean h (n + 1) (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
        (envCubeAhomFinite h n *ᵥ Pi.single i 1) i := by
    intro i
    have hh := envCubeMuMean_envCubeAhomFinite_sub_le h hinv (Pi.single i 1)
      (envCubeAhomFinite h n *ᵥ Pi.single i 1)
    rwa [sum_single_mul_eq, sum_single_mul_eq] at hh
  unfold envCubeOmegaD envCubeNuIncrement envCubeMuIncrement
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by linarith [hmin i]

end Rigidity.Conductance
