import PercolationClusterHomogenization.Proofs.Conductance.CubeNuMonotone
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuSubadditiveError
import PercolationClusterHomogenization.Proofs.Conductance.Integrability
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuEnergyDefect

/-!
# Second variation and the energy of the differences of the maximizers of `ν`, with conductances

The weighted analogues of `Proofs/Percolation/GeneralDim/CubeSecondVariation.lean` and
`Proofs/Percolation/GeneralDim/CubeNuEnergyDefect.lean`. Testing `μ(V, q)` and `ν(V, p)` on the
resolved subcubes `V` of scale `n` of a triadic cube `U` with the restrictions of the optimizers on
`U`, and keeping the second variation terms (Armstrong and Dario, Lemma 4.2), gives the
subadditivity inequalities with the energies of the differences on the left side
(`sum_envForm_sub_add_sum_envCubeMu_subcubes_le`, display (5.11);
`sum_envForm_sub_add_envCubeNu_le_sum_subcubes`). The energy is the weighted energy
`B_a` on the clusters `C_*(V)`.

For `ν` let `v` be the maximizer of `ν(U, p)` and `v_V` that of `ν(V, p)`
(`envCubeNuMaximizer`); the energy of the differences is
`D^ν_n(U, p) = ∑_V B_{a,V}(v|_V - v_V) / 2` (`envCubeNuDefect`). On the partition event,

`D^ν_n(U, p) + |U| ν(U, p) ≤ ∑_{x ∈ U} ν(V(x), p) + (3^d/2) |p|₁² (s G + |U| / s)`

(`envCubeNuDefect_add_le`), and, taking expectations under the environment law, for every triadic
cube `V` of scale `n ≤ U.scale`,

`E[D^ν_n(U, p)] ≤ |U| (E[ν(V, p)] - E[ν(U, p)] + C |p|₁² / 3^{n/2})`

(`exists_lintegral_envCubeNuDefect_le`; Armstrong and Dario, Lemma 5.4 for `ν`, display (5.10),
second term). The statements are the unit ones with ω := `openEdges a` and the energy `B_a`; the
only change of constants is the one forced by the weights, the factor `3^d/2` in place of the unit
`3^d/4` (the weighted energy is bounded by `2 |U| ν` with `ν ≤ d |p|₁²` and `d ≤ 3^d`, as in
`envCubeNu_mul_latticeVolume_le_sum_add`). The second variation, the comparison identity and the
quadratic dependence on the slope are in `CubeVariations.lean`; the coarse pairing splitting
(`cubeCoarsePairing_eq_sum_restrictExt_add`) and the expected number of exceptional vertices
(`exists_exceptional_error_le`) do not involve the conductances and are reused.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Subadditivity of `μ` with the weighted energies of the differences** (Armstrong and Dario,
proof of Lemma 5.4, display (5.11)). For any solutions `u_V` of the first variation equations of
`μ(V, q)` on the resolved subcubes `V` of scale `n`, the restriction of any solution `u` of the
first variation equation of `μ(U, q)` satisfies
`∑_V B_V(u|_V - u_V)/2 + ∑_{x ∈ U} 1{V(x) resolved} μ(V(x), q) ≤ |U| μ(U, q) + E_q(u)`. -/
theorem sum_envForm_sub_add_sum_envCubeMu_subcubes_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {n : ℕ} (hn : n ≤ U.scale) (q : Fin d → ℝ)
    {u : CubeFun (openEdges a) U} (hu : u ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U q w)
    (uV : (V : TriadicCube d) → CubeFun (openEdges a) V)
    (huV : ∀ V ∈ U.resolvedSubcubesAt (openEdges a) n, uV V ∈ envCubeHarmonic a V ∧
      ∀ w ∈ envCubeHarmonic a V,
        envForm a (crossingClusterVertices (openEdges a) V) w (uV V) =
          cubeCoarsePairing (openEdges a) V q w) :
    ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
        envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V u - uV V) (cubeRestrictExt V u - uV V) / 2 +
      ∑ x ∈ U.toIntegerCube.vertices,
        (if PartitionResolved (openEdges a) (triadicCubeAt n x)
          then envCubeMu a (triadicCubeAt n x) q else 0) ≤
      envCubeMu a U q * U.latticeVolume + ∑ x ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
        (if x + LatticeProb.unit i ∈ U.toIntegerCube.vertices ∧
            ¬ (PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
              x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices) then
          q i * (cubeCoarsen (openEdges a) U u (x + LatticeProb.unit i) -
            cubeCoarsen (openEdges a) U u x) else 0) := by
  set T := U.resolvedSubcubesAt (openEdges a) n
  have hV : ∀ V ∈ T, envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V u - uV V) (cubeRestrictExt V u - uV V) / 2 +
        V.latticeVolume * envCubeMu a V q =
      envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V u) (cubeRestrictExt V u) / 2 -
        cubeCoarsePairing (openEdges a) V q (cubeRestrictExt V u) := by
    intro V hVT
    obtain ⟨hVS, hVres⟩ := mem_resolvedSubcubesAt.1 hVT
    have hVU := TriadicCube.subset_of_mem_subcubesAt hn hVS
    have hmem : cubeRestrictExt V u ∈ envCubeHarmonic a V :=
      cubeRestrictExt_mem_envCubeHarmonic hVU
        (crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hVT) hu
    obtain ⟨huV1, huV2⟩ := huV V hVT
    have h := envCubeMu_mul_latticeVolume_add_envForm_sub hd hP hVres q huV1 huV2 hmem
    linarith
  have hBU := sum_envForm_restrictExt_le (a := a) T (Finset.filter_subset _ _)
    (fun V hV => crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hV) u
  have hℓ := cubeCoarsePairing_eq_sum_restrictExt_add hd hP hn q u
  have hμU : envCubeMu a U q * U.latticeVolume =
      envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
        cubeCoarsePairing (openEdges a) U q u := by
    rw [envCubeMu_mul_latticeVolume_eq hd hP hU q hu hvar, hvar u hu]
    ring
  have hL : ∑ x ∈ U.toIntegerCube.vertices,
      (if PartitionResolved (openEdges a) (triadicCubeAt n x)
        then envCubeMu a (triadicCubeAt n x) q else 0) =
      ∑ V ∈ T, V.latticeVolume * envCubeMu a V q :=
    sum_vertices_ite_triadicCubeAt_eq hn (fun V => envCubeMu a V q)
  rw [hL, ← Finset.sum_add_distrib, Finset.sum_congr rfl hV,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  linarith

/-- The weighted flux pairing of a function on the cluster of `U` splits into the flux pairings of
its restrictions to the resolved subcubes of scale `n` and the flux over the exceptional pairs. -/
theorem envFlux_eq_sum_restrictExt_add (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (p : Fin d → ℝ) (v : CubeFun (openEdges a) U) :
    envFlux a (crossingClusterVertices (openEdges a) U) p v =
      ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
        envFlux a (crossingClusterVertices (openEdges a) V) p (cubeRestrictExt V v) +
      (1 / 2 : ℝ) * ∑ x ∈ crossingClusterVertices (openEdges a) U,
        ∑ y ∈ crossingClusterVertices (openEdges a) U,
        (if IsResolvedSubcubePair (openEdges a) n x y then 0 else envFluxTerm a U p v x y) := by
  rw [sum_envFlux_restrictExt hd hP hn p v, envFlux_eq_sum, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (fun t => (1 / 2 : ℝ) * t) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [envFluxTerm]
  split_ifs <;> simp

/-- **Subadditivity of `ν` with the weighted energies of the differences** (Armstrong and Dario,
proof of Lemma 5.4, analogue of display (5.11) for `ν`). For any solutions `v_V` of the first
variation equations of `ν(V, p)` on the resolved subcubes `V` of scale `n`, the restriction of any
solution `v` of the first variation equation of `ν(U, p)` satisfies
`∑_V B_V(v|_V - v_V)/2 + |U| ν(U, p) ≤ ∑_{x ∈ U} 1{V(x) resolved} ν(V(x), p) + F_p^{exc}(v)`. -/
theorem sum_envForm_sub_add_envCubeNu_le_sum_subcubes (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (p : Fin d → ℝ) {v : CubeFun (openEdges a) U} (hv : v ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) p w)
    (vV : (V : TriadicCube d) → CubeFun (openEdges a) V)
    (hvV : ∀ V ∈ U.resolvedSubcubesAt (openEdges a) n, vV V ∈ envCubeHarmonic a V ∧
      ∀ w ∈ envCubeHarmonic a V,
        envForm a (crossingClusterVertices (openEdges a) V) w (vV V) =
          envFlux a (crossingClusterVertices (openEdges a) V) p w) :
    ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
        envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V v - vV V) (cubeRestrictExt V v - vV V) / 2 +
      envCubeNu a U p * U.latticeVolume ≤
      ∑ x ∈ U.toIntegerCube.vertices,
        (if PartitionResolved (openEdges a) (triadicCubeAt n x)
          then envCubeNu a (triadicCubeAt n x) p else 0) +
      (1 / 2 : ℝ) * ∑ x ∈ crossingClusterVertices (openEdges a) U,
        ∑ y ∈ crossingClusterVertices (openEdges a) U,
        (if IsResolvedSubcubePair (openEdges a) n x y then 0 else envFluxTerm a U p v x y) := by
  set T := U.resolvedSubcubesAt (openEdges a) n
  have hV : ∀ V ∈ T, envFlux a (crossingClusterVertices (openEdges a) V) p
        (cubeRestrictExt V v) -
        envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V v) (cubeRestrictExt V v) / 2 +
        envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V v - vV V) (cubeRestrictExt V v - vV V) / 2 =
      V.latticeVolume * envCubeNu a V p := by
    intro V hVT
    obtain ⟨hVS, -⟩ := mem_resolvedSubcubesAt.1 hVT
    have hVU := TriadicCube.subset_of_mem_subcubesAt hn hVS
    have hmem : cubeRestrictExt V v ∈ envCubeHarmonic a V :=
      cubeRestrictExt_mem_envCubeHarmonic hVU
        (crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hVT) hv
    obtain ⟨hvV1, hvV2⟩ := hvV V hVT
    have h := envFlux_sub_add_envForm_sub a p hvV1 hvV2 hmem
    rw [mul_comm, ← h]
    ring
  have hBU := sum_envForm_restrictExt_le (a := a) T (Finset.filter_subset _ _)
    (fun V hV => crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hV) v
  have hF := envFlux_eq_sum_restrictExt_add hd hP hn p v
  have hνU : envCubeNu a U p * U.latticeVolume =
      envFlux a (crossingClusterVertices (openEdges a) U) p v -
        envForm a (crossingClusterVertices (openEdges a) U) v v / 2 := by
    rw [envCubeNu_mul_latticeVolume_eq a p hv hvar, hvar v hv]
    ring
  have hL : ∑ x ∈ U.toIntegerCube.vertices,
      (if PartitionResolved (openEdges a) (triadicCubeAt n x)
        then envCubeNu a (triadicCubeAt n x) p else 0) =
      ∑ V ∈ T, V.latticeVolume * envCubeNu a V p :=
    sum_vertices_ite_triadicCubeAt_eq hn (fun V => envCubeNu a V p)
  have hsum := Finset.sum_congr rfl hV
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  rw [hL]
  linarith

/-- A maximizer of `ν(U, p)` for the environment `a`. -/
noncomputable def envCubeNuMaximizer (a : Environment d lam) (U : TriadicCube d)
    (p : Fin d → ℝ) : CubeFun (openEdges a) U :=
  (exists_envCubeNu_maximizer a (U := U) p).choose

theorem envCubeNuMaximizer_spec (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ) :
    envCubeNuMaximizer a U p ∈ envCubeHarmonic a U ∧ (∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w (envCubeNuMaximizer a U p) =
        envFlux a (crossingClusterVertices (openEdges a) U) p w) :=
  ⟨(exists_envCubeNu_maximizer a (U := U) p).choose_spec.1,
    (exists_envCubeNu_maximizer a (U := U) p).choose_spec.2.1⟩

/-- The weighted energy `D^ν_n(U, p)` of the differences between the maximizer of `ν(U, p)` and
the maximizers on the resolved subcubes of scale `n`. -/
noncomputable def envCubeNuDefect (a : Environment d lam) (U : TriadicCube d) (n : ℕ)
    (p : Fin d → ℝ) : ℝ :=
  ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
    envForm a (crossingClusterVertices (openEdges a) V)
      (cubeRestrictExt V (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V p)
      (cubeRestrictExt V (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V p) / 2

theorem envCubeNuDefect_nonneg (a : Environment d lam) (U : TriadicCube d) (n : ℕ)
    (p : Fin d → ℝ) : 0 ≤ envCubeNuDefect a U n p :=
  Finset.sum_nonneg fun _ _ => div_nonneg (envForm_self_nonneg _ _ _) (by norm_num)

/-- **Deterministic form of Lemma 5.4 for `ν` with conductances**: on the partition event, for
every `s > 0`,
`D^ν_n(U, p) + |U| ν(U, p) ≤ ∑_{x ∈ U} ν(V(x), p) + (3^d/2) |p|₁² (s G + |U| / s)`.
The constant is `3^d/2`, not the unit `3^d/4`, as in `envCubeNu_mul_latticeVolume_le_sum_add`. -/
theorem envCubeNuDefect_add_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (p : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    envCubeNuDefect a U n p + envCubeNu a U p * U.latticeVolume ≤
      ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p +
        3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
          (s * subcubeExceptionalCount (openEdges a) U n + U.latticeVolume / s) := by
  obtain ⟨hv, hvar⟩ := envCubeNuMaximizer_spec a U p
  have h := sum_envForm_sub_add_envCubeNu_le_sum_subcubes hd hP hn p hv hvar
    (fun V => envCubeNuMaximizer a V p) (fun V _ => envCubeNuMaximizer_spec a V p)
  have hdrop : ∑ x ∈ U.toIntegerCube.vertices,
      (if PartitionResolved (openEdges a) (triadicCubeAt n x)
        then envCubeNu a (triadicCubeAt n x) p else 0) ≤
      ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p :=
    Finset.sum_le_sum fun x _ => by
      split_ifs
      · exact le_rfl
      · exact envCubeNu_nonneg a _ p
  have hB : 2 * envForm a (crossingClusterVertices (openEdges a) U)
      (envCubeNuMaximizer a U p) (envCubeNuMaximizer a U p) ≤
      4 * 3 ^ d * U.latticeVolume * (∑ i, |p i|) ^ 2 := by
    have h1 := envCubeNu_mul_latticeVolume_eq a p hv hvar
    have h2 := envCubeNu_le a U p
    have hvol := U.latticeVolume_pos
    have hd3 : (d : ℝ) ≤ 3 ^ d := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    have hP2 : 0 ≤ (∑ i, |p i|) ^ 2 := sq_nonneg _
    have h3 : envCubeNu a U p * U.latticeVolume ≤ d * (∑ i, |p i|) ^ 2 * U.latticeVolume :=
      mul_le_mul_of_nonneg_right h2 hvol.le
    have h4 : (d : ℝ) * (∑ i, |p i|) ^ 2 * U.latticeVolume ≤
        3 ^ d * (∑ i, |p i|) ^ 2 * U.latticeVolume :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd3 hP2) hvol.le
    linarith
  have herr := envFlux_error_le hd hP hn p (envCubeNuMaximizer a U p) hs hB
  have hD : envCubeNuDefect a U n p = ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
      envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V p)
        (cubeRestrictExt V (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V p) / 2 := rfl
  rw [hD]
  linarith

/-- **The expected defect of `ν`, uniformly** (Lemma 5.4): `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeNuDefect_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U V : TriadicCube d) (p : Fin d → ℝ), V.scale ≤ U.scale →
      ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a U V.scale p)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (U.latticeVolume *
          (∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) -
            ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) +
              C * (∑ i, |p i|) ^ 2 / √3 ^ V.scale)) := by
  obtain ⟨C, hC, herr⟩ := exists_exceptional_error_le hd
    (prob := prob) hpc
  refine ⟨3 ^ d / 2 * C, by positivity, fun P₀ h hp U V p hn => ?_⟩
  subst hp
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set n := V.scale
  set t := √3 ^ n with ht
  have ht0 : 0 < t := by positivity
  have hd0 : 0 < d := by omega
  have hvol := U.latticeVolume_pos
  have hmeas : ∀ x, MeasurableSet {a : Environment d lam | ExceptionalMajorant (openEdges a) n x} :=
    fun x => (measurableSet_exceptionalMajorant n x).preimage measurable_openEdges
  obtain ⟨G', hG'⟩ : ∃ G' : Environment d lam → ℝ, G' = fun a => ∑ x ∈ U.toIntegerCube.vertices,
      {a | ExceptionalMajorant (openEdges a) n x}.indicator 1 a := ⟨_, rfl⟩
  have hInd : ∀ x, Integrable ({a : Environment d lam |
      ExceptionalMajorant (openEdges a) n x}.indicator (1 : Environment d lam → ℝ)) μ := fun x =>
    (integrable_const (1 : ℝ)).indicator (hmeas x)
  have hGint : Integrable G' μ := by
    rw [hG']
    exact integrable_finsetSum _ fun x _ => hInd x
  have hGval : ∫ a, G' a ∂μ = ∑ x ∈ U.toIntegerCube.vertices,
      (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal := by
    rw [hG']
    beta_reduce
    rw [integral_finsetSum _ fun x _ => hInd x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_one (hmeas x), measureReal_def, environmentLaw_exceptionalMajorant]
  have hK0 : 0 ≤ 3 ^ d / 2 * (∑ i, |p i|) ^ 2 := by positivity
  set g : Environment d lam → ℝ := fun a => ∑ x ∈ U.toIntegerCube.vertices,
      envCubeNu a (triadicCubeAt n x) p + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
        (t * G' a + U.latticeVolume / t) - envCubeNu a U p * U.latticeVolume with hg
  have hpoint : ∀ᵐ a ∂μ, envCubeNuDefect a U n p ≤ g a := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a hP
    have h1 := envCubeNuDefect_add_le hd0 hP hn p ht0
    have hGle : subcubeExceptionalCount (openEdges a) U n ≤ G' a := by
      have e : ∑ x ∈ U.toIntegerCube.vertices,
          {a | ExceptionalMajorant (openEdges a) n x}.indicator 1 a =
          ((U.toIntegerCube.vertices.filter fun x => ExceptionalMajorant (openEdges a) n x).card :
            ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
        split_ifs <;> simp
      rw [hG']
      beta_reduce
      rw [subcubeExceptionalCount, e]
      exact_mod_cast Finset.card_le_card fun x hx => by
        obtain ⟨hxC, hxe⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_filter _ hxC,
          exceptionalMajorant_of_isSubcubeExceptional hP hxe⟩
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGle ht0.le) hK0
    simp only [hg]
    nlinarith
  have hint_s : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
      envCubeNu a (triadicCubeAt n x) p) μ :=
    integrable_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p
  have hint_G : Integrable (fun a => 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
      (t * G' a + U.latticeVolume / t)) μ :=
    ((hGint.const_mul t).add (integrable_const _)).const_mul _
  have hint_U : Integrable (fun a => envCubeNu a U p * U.latticeVolume) μ :=
    (integrable_envCubeNu h.carried U p).mul_const _
  have hint_g : Integrable g μ := (hint_s.add hint_G).sub hint_U
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hpoint] with a ha
    exact (envCubeNuDefect_nonneg a U n p).trans ha
  have hS : ∫ a, ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p ∂μ =
      U.latticeVolume * ∫ a, envCubeNu a V p ∂μ := by
    rw [integral_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p,
      Finset.sum_congr rfl fun x _ => integral_envCubeNu_eq_of_scale_eq h.carried
        (scale_triadicCubeAt n x).symm p, Finset.sum_const, nsmul_eq_mul,
      U.card_toIntegerCube_vertices]
  have hGs : Integrable (fun a => t * G' a) μ := hGint.const_mul t
  have hG : ∫ a, 3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * G' a + U.latticeVolume / t) ∂μ =
      3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * ∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
          U.latticeVolume / t) := by
    rw [integral_const_mul, integral_add hGs (integrable_const _), integral_const_mul, hGval,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hgval : ∫ a, g a ∂μ = U.latticeVolume * ∫ a, envCubeNu a V p ∂μ +
      3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * ∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
          U.latticeVolume / t) -
      (∫ a, envCubeNu a U p ∂μ) * U.latticeVolume := by
    have hint_sG : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
        envCubeNu a (triadicCubeAt n x) p + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
          (t * G' a + U.latticeVolume / t)) μ := hint_s.add hint_G
    simp only [hg]
    rw [integral_sub hint_sG hint_U, integral_add hint_s hint_G, hS, hG, integral_mul_const]
  have hbound := herr U n hn
  calc ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a U n p) ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ :=
        lintegral_mono_ae (hpoint.mono fun a ha => ENNReal.ofReal_le_ofReal ha)
    _ = ENNReal.ofReal (∫ a, g a ∂μ) := (ofReal_integral_eq_lintegral_ofReal hint_g hg0).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hgval]
        have hK := mul_le_mul_of_nonneg_left hbound hK0
        have e1 : 3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * ∑ x ∈ U.toIntegerCube.vertices,
            (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
              U.latticeVolume / t) =
            U.latticeVolume * (3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
              (t * (∑ x ∈ U.toIntegerCube.vertices,
                (latticeBondLaw d (openProbability P₀)
                  {ω | ExceptionalMajorant ω n x}).toReal) / U.latticeVolume + 1 / t)) := by
          field_simp
        have e2 : U.latticeVolume * (3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (C / t)) =
            U.latticeVolume * (3 ^ d / 2 * C * (∑ i, |p i|) ^ 2 / t) := by ring
        rw [e1]
        have := mul_le_mul_of_nonneg_left hK hvol.le
        rw [e2] at this
        nlinarith

/-- **Lemma 5.4 of Armstrong and Dario for `ν` with conductances** (display (5.10), second term,
before summing the increments), in every dimension `d ≥ 2`: for triadic cubes `V`, `U` with
`n = V.scale ≤ U.scale`,
`E[D^ν_n(U, p)] ≤ |U| (E[ν(V, p)] - E[ν(U, p)] + C |p|₁² / 3^{n/2})`;
the constant `C` carries the factor `3^d/2` of `envCubeNuDefect_add_le`. -/
theorem exists_lintegral_envCubeNuDefect_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V : TriadicCube d) (p : Fin d → ℝ), V.scale ≤ U.scale →
      ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a U V.scale p)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (U.latticeVolume *
          (∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) -
            ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) +
              C * (∑ i, |p i|) ^ 2 / √3 ^ V.scale)) := by
  obtain ⟨C, hC, H⟩ := exists_lintegral_envCubeNuDefect_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


end Rigidity.Conductance
