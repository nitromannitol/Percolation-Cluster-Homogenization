import PercolationClusterHomogenization.Proofs.Conductance.RestrictFieldBoundsEnv
import PercolationClusterHomogenization.Proofs.Conductance.SubcubeCrossingEnv
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuMeasurableEnv
import PercolationClusterHomogenization.Proofs.Conductance.FieldPairingEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOneVarEst

/-!
# Display (5.30) of Armstrong and Dario in every dimension, with conductances

The weighted version of `Proofs/Cluster/GeneralOneVarEst.lean`: Steps 1–3 of the proof of Lemma 5.7
up to display (5.30). Let `g` be the solenoidal field of scale `n` in the direction `e_k`
(`cubeSolenoidalField`, bounded by `10`, divergence free) and `V` run over the `3^d` subcubes of
scale `n` of `□_{n+1}`. For environments with the source assumptions (`d ≥ 2`),
`E[|∑_V |□_n|⁻¹ ⟨∇[u(·, V, q)]_𝒫, g⟩_V|²] ≤ C |q|² (τ_n + 3^{-n/4})` for `n ≥ 2d`, with `u` the
minimizers of the weighted `μ` and `τ_n = envCubeTau h n`, under the environment law
(`exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env`).

The proof is the unit one with the weighted inputs: the pointwise bound is the unit algebra
(`sq_sum_div_le_of_neg_sum`, the vanishing `latticeEdgePairing_cubeSolenoidalField_eq_zero` and the
arithmetic `crossing_arith_general` are used as they are) with the quantity of Lemma 5.5 for a
field `envCubeMuRestrictFieldError` (`ofReal_sum_subcube_cubeSolenoidal_sq_le_env`); the
expectations are Step 2 with conductances
(`exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le`, `SubcubeCrossingEnv.lean`) and
Lemma 5.5 for a field (`exists_lintegral_envCubeMuRestrictFieldError_le`). The coarsened minimizers
of the weighted `μ` across an edge are measurable functions of the environment
(`measurable_envCubeMuMinimizer_edge`, by polarization through `μ_{g,p}` with conductances,
`cubeFieldPairing_eq_envCubeMuGen`).

**Constant changes:** none beyond those of the two inputs, in which `λ` enters
(`λ⁻¹ Λ₀`, `λ⁻²` in the majorants, and the constants of Step 2): the constant of the statement
is the unit expression `100 (2 C₂ (2 · 3^{2d+1}) + 2 · 3^{2d} C₁)` in the weighted `C₁`, `C₂`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Measurability of the coarsened minimizers of the weighted `μ` across an edge.** For `x` and
`x + eᵢ` in `V`, the difference `[u(·, V, q)]_𝒫(x + eᵢ) - [u(·, V, q)]_𝒫(x)` is a measurable
function of the environment: it is the pairing of `u(·, V, q)` with the field supported on that
edge, given by polarization through `μ_{g,p}` with conductances on the event that the partition
exists and resolves `V`, and zero off this event. -/
theorem measurable_envCubeMuMinimizer_edge (hd : 0 < d) (V : TriadicCube d) (q : Fin d → ℝ)
    {x : Vertex d} {i : Fin d} (hx : x ∈ V.toIntegerCube.vertices)
    (hxi : x + LatticeProb.unit i ∈ V.toIntegerCube.vertices) :
    Measurable fun a : Environment d lam =>
      cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
        cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) x) := by
  set g : Vertex d → Fin d → ℝ := fun y k => if y = x ∧ k = i then 1 else 0 with hg
  set g' : Vertex d → Fin d → ℝ := fun _ => q with hg'
  have hpair : ∀ (a : Environment d lam) (u : CubeFun (openEdges a) V),
      cubeFieldPairing (openEdges a) V g u =
        cubeExtend (openEdges a) V u (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
          cubeExtend (openEdges a) V u (partitionAnchor (openEdges a) x) := by
    intro a u
    rw [cubeFieldPairing_apply, Finset.sum_eq_single_of_mem x hx,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hg, hxi]
    all_goals intro b _ hb; simp [hg, hb]
  have hpol : ∀ a : Environment d lam,
      cubeFieldPairing (openEdges a) V g (envCubeMuMinimizer a V q) =
      -V.latticeVolume *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V (g + g') 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g' 0 else 0)) := by
    intro a
    by_cases hω : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
    · rw [if_pos hω, if_pos hω, if_pos hω]
      obtain ⟨hu, hfv⟩ := envCubeMuMinimizer_spec hd hω.1 hω.2 q
      exact cubeFieldPairing_eq_envCubeMuGen hd hω.1 hω.2 hu
        (fun w hw => by
          rw [hfv w hw, cubeCoarsePairing_eq_cubeFieldPairing_const, cubeFluxPairing_zero_slope,
            add_zero, envFlux_zero_slope, add_zero]) g
    · rw [if_neg hω, if_neg hω, if_neg hω]
      have h0 : envCubeMuMinimizer a V q = 0 := by
        rw [envCubeMuMinimizer, dif_neg fun h => hω ⟨h.2.1, h.2.2⟩]
      rw [h0, map_zero]
      ring
  have hfun : (fun a : Environment d lam =>
      cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
        cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) x)) =
      fun a => -V.latticeVolume *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V (g + g') 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g' 0 else 0)) := by
    funext a
    rw [← hpair, hpol]
  rw [hfun]
  exact (((measurable_envCubeMuGen_indicator V (g + g') 0).sub
    (measurable_envCubeMuGen_indicator V g 0)).sub
      (measurable_envCubeMuGen_indicator V g' 0)).const_mul _

/-- The pairing of a fixed field over a subset `D` of `U` with the coarsened gradient of the
minimizer of the weighted `μ(U, q)` is a measurable function of the environment. -/
theorem aemeasurable_latticeEdgePairing_envCubeMuMinimizer (hd : 0 < d)
    {μ : Measure (Environment d lam)} {U : TriadicCube d} {D : Finset (Vertex d)}
    (hDU : D ⊆ U.toIntegerCube.vertices) (g : Vertex d → Fin d → ℝ) (q : Fin d → ℝ) :
    AEMeasurable (fun a => latticeEdgePairing D g
      (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
        (partitionAnchor (openEdges a) x))) μ :=
  aemeasurable_latticeEdgePairing_of_edge D g fun _ hx _ hxi =>
    (measurable_envCubeMuMinimizer_edge hd U q (hDU hx) (hDU hxi)).aemeasurable

/-- **The pointwise bound of display (5.30), with conductances.** The square of the normalized sum
of the subcube pairings with the solenoidal field is at most `2 · 3^{-2dn}` times the square of the
crossing term plus `2 · 3^{2d}` times the quantity of Lemma 5.5 with the field. -/
theorem ofReal_sum_subcube_cubeSolenoidal_sq_le_env (a : Environment d lam) {n : ℕ} (hn : 2 ≤ n)
    (q : Fin d → ℝ) {k l : Fin d} (hkl : k ≠ l) :
    ENNReal.ofReal ((∑ V ∈ (⟨n + 1, 0⟩ : TriadicCube d).subcubesAt n,
        latticeEdgePairing V.toIntegerCube.vertices (cubeSolenoidalField n k l)
          (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
            (partitionAnchor (openEdges a) x)) / ((3 : ℝ) ^ n) ^ d) ^ 2) ≤
      ENNReal.ofReal (2 / (((3 : ℝ) ^ n) ^ d) ^ 2) *
        ENNReal.ofReal ((latticeEdgePairing (⟨n + 1, 0⟩ : TriadicCube d).toIntegerCube.vertices
            (cubeSolenoidalField n k l) (fun x => cubeExtend (openEdges a)
              (⟨n + 1, 0⟩ : TriadicCube d) (envCubeMuMinimizer a (⟨n + 1, 0⟩ : TriadicCube d) q)
              (partitionAnchor (openEdges a) x)) -
          ∑ V ∈ (⟨n + 1, 0⟩ : TriadicCube d).subcubesAt n,
            latticeEdgePairing V.toIntegerCube.vertices (cubeSolenoidalField n k l)
              (fun x => cubeExtend (openEdges a) (⟨n + 1, 0⟩ : TriadicCube d)
                (envCubeMuMinimizer a (⟨n + 1, 0⟩ : TriadicCube d) q)
                (partitionAnchor (openEdges a) x))) ^ 2) +
        ENNReal.ofReal (2 * (((⟨n + 1, 0⟩ : TriadicCube d).subcubesAt n).card : ℝ) ^ 2) *
          ENNReal.ofReal (envCubeMuRestrictFieldError a (⟨n + 1, 0⟩ : TriadicCube d) n q
            (cubeSolenoidalField n k l)) := by
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hU
  set g := cubeSolenoidalField n k l with hgdef
  set fU : Vertex d → ℝ := fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
    (partitionAnchor (openEdges a) x) with hfU
  have hsol := latticeEdgePairing_cubeSolenoidalField_eq_zero hn hkl fU
  have hc : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
  have hreal := sq_sum_div_le_of_neg_sum (s := U.subcubesAt n)
    (fun V => latticeEdgePairing V.toIntegerCube.vertices g fU)
    (fun V => latticeEdgePairing V.toIntegerCube.vertices g
      (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
        (partitionAnchor (openEdges a) x)))
    (A := latticeEdgePairing U.toIntegerCube.vertices g fU -
      ∑ V ∈ U.subcubesAt n, latticeEdgePairing V.toIntegerCube.vertices g fU)
    (by rw [hsol, zero_sub]) hc
  have hfe : ((U.subcubesAt n).card : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n,
      ((latticeEdgePairing V.toIntegerCube.vertices g fU -
        latticeEdgePairing V.toIntegerCube.vertices g
          (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
            (partitionAnchor (openEdges a) x))) / ((3 : ℝ) ^ n) ^ d) ^ 2 =
      envCubeMuRestrictFieldError a U n q g := by
    rw [envCubeMuRestrictFieldError, cubeRestrictFieldError]
    congr 1
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [TriadicCube.latticeVolume, TriadicCube.scale_of_mem_subcubesAt hV]
  rw [hfe] at hreal
  have hfe0 : 0 ≤ envCubeMuRestrictFieldError a U n q g :=
    cubeRestrictFieldError_nonneg _ _ _ _ _
  rw [← Finset.sum_div]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]

/-- **Display (5.30), uniformly** (proof of Lemma 5.7, Step 3): `C` is chosen before `P₀`. -/
theorem exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n : ℕ, 2 * d ≤ n → ∀ (q : Fin d → ℝ) (k l : Fin d), k ≠ l →
      ∫⁻ a, ENNReal.ofReal ((∑ V ∈ (⟨n + 1, 0⟩ : TriadicCube d).subcubesAt n,
          latticeEdgePairing V.toIntegerCube.vertices (cubeSolenoidalField n k l)
            (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
              (partitionAnchor (openEdges a) x)) / ((3 : ℝ) ^ n) ^ d) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₁, hC₁, hfield⟩ := exists_lintegral_envCubeMuRestrictFieldError_le_unif hd hpc
  obtain ⟨C₂, hC₂, hcross⟩ := exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le_unif hd hpc
    (a := 4 * d) (by omega)
  set N : ℝ := (3 : ℝ) ^ d with hNdef
  refine ⟨100 * (2 * C₂ * (2 * 3 ^ (2 * d + 1)) + 2 * N ^ 2 * C₁), by positivity,
    fun P₀ h hp n hn q k l hkl => ?_⟩
  subst hp
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hU
  have hUs : U.scale = n + 1 := rfl
  have hnU : n ≤ U.scale := by omega
  set g := cubeSolenoidalField n k l with hgdef
  have hg : ∀ x i, |g x i| ≤ 10 := abs_cubeSolenoidalField_le n k l
  set P := ∑ i, q i ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  set μ := environmentLaw d lam P₀ h.carried with hμ
  have hfield := hfield P₀ h rfl
  have hcross := hcross P₀ h rfl
  have hcard : ((U.subcubesAt n).card : ℝ) = N := by
    have h := card_subcubesAt_mul_general U hnU
    rw [TriadicCube.latticeVolume, hUs, pow_succ, mul_pow] at h
    have h3 : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
    rw [hNdef]
    field_simp at h
    linarith
  -- the crossing term
  set Xc : Environment d lam → ℝ := fun a => (latticeEdgePairing U.toIntegerCube.vertices g
      (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
        (partitionAnchor (openEdges a) x)) -
    ∑ V ∈ U.subcubesAt n, latticeEdgePairing V.toIntegerCube.vertices g
      (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
        (partitionAnchor (openEdges a) x))) ^ 2 with hXc
  have hXcm : AEMeasurable Xc μ := by
    refine ((aemeasurable_latticeEdgePairing_envCubeMuMinimizer hd0 subset_rfl g q).sub
      (Finset.aemeasurable_fun_sum _ fun V hV =>
        aemeasurable_latticeEdgePairing_envCubeMuMinimizer hd0 ?_ g q)).pow_const 2
    intro x hx
    rw [TriadicCube.mem_toIntegerCube_vertices] at hx ⊢
    exact TriadicCube.subset_of_mem_subcubesAt hnU hV hx
  have hcb := hcross U n hnU q g 10 hg
  have hfb := hfield n (n + 1) q g 10 hg hn (by omega) (by omega)
  rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add] at hfb
  refine (lintegral_mono fun a =>
    ofReal_sum_subcube_cubeSolenoidal_sq_le_env a (by omega) q hkl).trans ?_
  rw [lintegral_add_left' ((hXcm.ennreal_ofReal).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_of_nonneg_left hcb zero_le)
    (mul_le_mul_of_nonneg_left hfb zero_le)).trans ?_
  have hvol0 := U.latticeVolume_pos
  have hτn := envCubeTau_nonneg h n
  rw [hcard, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by positivity) hP0) (by positivity)) hvol0.le) (by positivity)))
      (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hC₁ (mul_nonneg (by positivity) hP0))
        (add_nonneg hτn (by positivity))))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvU : U.latticeVolume = ((3 : ℝ) ^ (n + 1)) ^ d := by rw [TriadicCube.latticeVolume, hUs]
  rw [hvU, ← three_rpow_neg_div_four_eq]
  set x := (3 : ℝ) ^ (-(n : ℝ) / 4) with hx
  set τ := envCubeTau h n with hτ
  have hτ0 : 0 ≤ τ := envCubeTau_nonneg h n
  have hx0 : 0 ≤ x := by positivity
  have harith := crossing_arith_general hd0 n
  set y := 2 / (((3 : ℝ) ^ n) ^ d) ^ 2 * (((3 : ℝ) ^ (n + 1)) ^ d / 3 ^ n) *
    ((3 : ℝ) ^ (n + 1)) ^ d * (((3 : ℝ) ^ (n + 1)) ^ d) ^ (1 / ((4 * d : ℕ) : ℝ)) with hy
  have e1 : 2 / (((3 : ℝ) ^ n) ^ d) ^ 2 * (C₂ * 10 ^ 2 * P * (((3 : ℝ) ^ (n + 1)) ^ d / 3 ^ n) *
      ((3 : ℝ) ^ (n + 1)) ^ d * (((3 : ℝ) ^ (n + 1)) ^ d) ^ (1 / ((4 * d : ℕ) : ℝ))) =
      C₂ * 100 * P * y := by
    rw [hy]
    ring
  rw [e1]
  have hy' : C₂ * 100 * P * y ≤ C₂ * 100 * P * (2 * 3 ^ (2 * d + 1) * x) :=
    mul_le_mul_of_nonneg_left harith (by positivity)
  have h2 : 2 * N ^ 2 * (C₁ * (10 ^ 2 * P) * (τ + x)) =
      100 * (2 * N ^ 2 * C₁) * P * (τ + x) := by ring
  rw [h2]
  have h3 : C₂ * 100 * P * (2 * 3 ^ (2 * d + 1) * x) ≤
      100 * (2 * C₂ * (2 * 3 ^ (2 * d + 1))) * P * (τ + x) := by
    have : x ≤ τ + x := by linarith
    calc C₂ * 100 * P * (2 * 3 ^ (2 * d + 1) * x)
        = 100 * (C₂ * (2 * 3 ^ (2 * d + 1))) * P * x := by ring
      _ ≤ 100 * (C₂ * (2 * 3 ^ (2 * d + 1))) * P * (τ + x) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 100 * (2 * C₂ * (2 * 3 ^ (2 * d + 1))) * P * (τ + x) := by
          gcongr
          linarith
  nlinarith

/-- **Display (5.30) of Armstrong and Dario with conductances** (proof of Lemma 5.7, Step 3, every
dimension `d ≥ 2`): for `n ≥ 2d` and the solenoidal field `g` of scale `n` in a coordinate
direction, `E[|∑_V |□_n|⁻¹ ⟨∇[u(·, V, q)]_𝒫, g⟩_V|²] ≤ C |q|² (τ_n + 3^{-n/4})`, the sum running
over the subcubes `V` of scale `n` of `□_{n+1}`, `u` the minimizers of the weighted `μ`. -/
theorem exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env [NeZero d]
    {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 * d ≤ n → ∀ (q : Fin d → ℝ) (k l : Fin d), k ≠ l →
      ∫⁻ a, ENNReal.ofReal ((∑ V ∈ (⟨n + 1, 0⟩ : TriadicCube d).subcubesAt n,
          latticeEdgePairing V.toIntegerCube.vertices (cubeSolenoidalField n k l)
            (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
              (partitionAnchor (openEdges a) x)) / ((3 : ℝ) ^ n) ^ d) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4))) := by
  obtain ⟨C, hC0, H⟩ :=
    exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC0, H P₀ h rfl⟩


end Rigidity.Conductance
