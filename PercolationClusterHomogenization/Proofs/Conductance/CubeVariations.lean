import PercolationClusterHomogenization.Proofs.Conductance.CubeTools
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeVariations

/-!
# Attainment and variations of the weighted cube formulas

The weighted analogues, for `envCubeMu`, `envCubeNu` and `envCubeHarmonic`, of the unit-conductance
results on a triadic cube `U` (`exists_cubeHarmonic_minimizer`, `cubeMu_le`, `le_cubeNu`,
`cubeMu_nonpos` and the second variations of `CubeVariations.lean`), with the form `envForm`, the
flux `envFlux` and the unweighted coarse pairing `cubeCoarsePairing (openEdges a) U`.

On the partition event and a resolved cube, a function on the crossing cluster of `U` of zero
weighted energy is constant, so it has zero coarse pairing; hence the infimum defining `μ(U, q)` is
attained at a solution of the first variation equation (AD18.tex:1721–1742, Lemma 4.2). The
supremum defining `ν(U, p)` is attained for every environment and every cube. At a solution `u`
(resp. `v`) the second variations `|U| μ(U, q) + B(w − u, w − u) / 2 = B(w, w) / 2 − ℓ_q(w)` and
`F_p(w) − B(w, w) / 2 + B(w − v, w − v) / 2 = |U| ν(U, p)` hold (AD18.tex, (4.4), (4.6)), which
give `|U| μ = −B(u, u) / 2` (first line of (4.19)), `|U| ν = B(v, v) / 2` ((4.7), second line of
(4.19)) and the comparison identity (4.8). The
maps `q ↦ μ(U, q)` and `p ↦ ν(U, p)` are quadratic forms.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- On the partition event and the cluster of a resolved cube, a function of zero weighted energy
is constant. -/
theorem envCubeExtend_eq_of_envForm_self_eq_zero (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} (hU : PartitionResolved (openEdges a) U)
    {u : CubeFun (openEdges a) U}
    (h : envForm a (crossingClusterVertices (openEdges a) U) u u = 0) {x y : Vertex d}
    (hx : x ∈ U.crossingCluster (openEdges a)) (hy : y ∈ U.crossingCluster (openEdges a)) :
    cubeExtend (openEdges a) U u x = cubeExtend (openEdges a) U u y := by
  refine eq_of_joinedWithin_of_adj_eq (S := ↑(crossingClusterVertices (openEdges a) U))
    (fun b hb c hc hbc => ?_) (joinedWithin_crossingClusterVertices hd hP hU hx hy)
  rw [cubeExtend_apply_of_mem u hb, cubeExtend_apply_of_mem u hc]
  exact eq_of_envForm_self_eq_zero h (x := ⟨b, hb⟩) (y := ⟨c, hc⟩) hbc

/-- The coarse pairing vanishes on the null space of the weighted Dirichlet form. -/
theorem cubeCoarsePairing_eq_zero_of_envForm (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} (hU : PartitionResolved (openEdges a) U)
    (q : Fin d → ℝ) {u : CubeFun (openEdges a) U}
    (h : envForm a (crossingClusterVertices (openEdges a) U) u u = 0) :
    cubeCoarsePairing (openEdges a) U q u = 0 := by
  classical
  rw [cubeCoarsePairing_apply]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hxi
  · have hxU : x ∈ U.vertices := (U.mem_toIntegerCube_vertices x).1 hx
    have hxiU : x + LatticeProb.unit i ∈ U.vertices := (U.mem_toIntegerCube_vertices _).1 hxi
    rw [envCubeExtend_eq_of_envForm_self_eq_zero hd hP hU h
      (partitionAnchor_mem_crossingCluster_of_resolved hd hP hU hxiU)
      (partitionAnchor_mem_crossingCluster_of_resolved hd hP hU hxU)]
    ring
  · rfl

/-- **Optimizers.** For every linear functional on functions on the crossing cluster of `U`
vanishing on the functions of zero weighted energy, the first-variation equation has a solution in
`A_*(U)`, which minimizes `B u u / 2 - ℓ u` over `A_*(U)`. -/
theorem exists_envCubeHarmonic_minimizer (a : Environment d lam) (U : TriadicCube d)
    (ℓ : Module.Dual ℝ (CubeFun (openEdges a) U))
    (hℓ : ∀ u, envForm a (crossingClusterVertices (openEdges a) U) u u = 0 → ℓ u = 0) :
    ∃ u ∈ envCubeHarmonic a U, ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u = ℓ w ∧
      envForm a (crossingClusterVertices (openEdges a) U) u u / 2 - ℓ u ≤
        envForm a (crossingClusterVertices (openEdges a) U) w w / 2 - ℓ w :=
  exists_envForm_minimizer a (S := crossingClusterVertices (openEdges a) U)
    (envCubeHarmonic a U) ℓ hℓ

/-- **First variation for `μ`** (AD18.tex:1721–1742, Lemma 4.2). On the partition event and for a
resolved cube, `μ(U, q)` is attained at a function `u ∈ A_*(U)` solving `B w u = ℓ_q w` for all
`w ∈ A_*(U)`. -/
theorem exists_envCubeMu_minimizer (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    ∃ u ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w u =
          cubeCoarsePairing (openEdges a) U q w) ∧
      envCubeMu a U q =
        (envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
          cubeCoarsePairing (openEdges a) U q u) / U.latticeVolume := by
  obtain ⟨u, hu, hmin⟩ := exists_envCubeHarmonic_minimizer a U (cubeCoarsePairing (openEdges a) U q)
    (fun v hv => cubeCoarsePairing_eq_zero_of_envForm hd hP hU q hv)
  refine ⟨u, hu, fun w hw => (hmin w hw).1, ?_⟩
  have hvol := U.latticeVolume_pos
  set f : envCubeHarmonic a U → ℝ := fun w =>
    (envForm a (crossingClusterVertices (openEdges a) U) w w / 2 -
      cubeCoarsePairing (openEdges a) U q w) / U.latticeVolume with hf
  have hμ : envCubeMu a U q = ⨅ w, f w := rfl
  have hle : ∀ w, (envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
      cubeCoarsePairing (openEdges a) U q u) / U.latticeVolume ≤ f w :=
    fun w => div_le_div_of_nonneg_right ((hmin w.1 w.2).2) hvol.le
  have hfu : f ⟨u, hu⟩ = (envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
      cubeCoarsePairing (openEdges a) U q u) / U.latticeVolume := rfl
  rw [hμ]
  apply le_antisymm
  · rw [← hfu]
    exact ciInf_le ⟨f ⟨u, hu⟩, by rintro _ ⟨w, rfl⟩; rw [hfu]; exact hle w⟩ _
  · exact le_ciInf hle

/-- **First variation for `ν`** (AD18.tex:1743–1751, Lemma 4.2). For every environment and every
triadic cube, `ν(U, p)` is attained at a function `v ∈ A_*(U)` solving `B w v = F_p w` for all
`w ∈ A_*(U)`. -/
theorem exists_envCubeNu_maximizer (a : Environment d lam) {U : TriadicCube d} (p : Fin d → ℝ) :
    ∃ v ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w v =
          envFlux a (crossingClusterVertices (openEdges a) U) p w) ∧
      envCubeNu a U p =
        (-(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) +
          envFlux a (crossingClusterVertices (openEdges a) U) p v) / U.latticeVolume := by
  obtain ⟨v, hv, hmin⟩ := exists_envCubeHarmonic_minimizer a U
    (envFlux a (crossingClusterVertices (openEdges a) U) p)
    (fun w hw => envFlux_eq_zero_of_envForm p hw)
  refine ⟨v, hv, fun w hw => (hmin w hw).1, ?_⟩
  have hvol := U.latticeVolume_pos
  set f : envCubeHarmonic a U → ℝ := fun w =>
    (-(envForm a (crossingClusterVertices (openEdges a) U) w w / 2) +
      envFlux a (crossingClusterVertices (openEdges a) U) p w) / U.latticeVolume with hf
  have hν : envCubeNu a U p = ⨆ w, f w := rfl
  have hle : ∀ w, f w ≤ (-(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) +
      envFlux a (crossingClusterVertices (openEdges a) U) p v) / U.latticeVolume := by
    intro w
    refine div_le_div_of_nonneg_right ?_ hvol.le
    linarith [(hmin w.1 w.2).2]
  have hfv : f ⟨v, hv⟩ = (-(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) +
      envFlux a (crossingClusterVertices (openEdges a) U) p v) / U.latticeVolume := rfl
  rw [hν]
  apply le_antisymm
  · exact ciSup_le hle
  · rw [← hfv]
    exact le_ciSup ⟨f ⟨v, hv⟩, by rintro _ ⟨w, rfl⟩; rw [hfv]; exact hle w⟩ _

/-- `μ(U, q)` is at most the value of any competitor. -/
theorem envCubeMu_le (hd : 0 < d) {a : Environment d lam} (hP : PartitionEvent (openEdges a))
    {U : TriadicCube d} (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ)
    {w : CubeFun (openEdges a) U} (hw : w ∈ envCubeHarmonic a U) :
    envCubeMu a U q ≤
      (envForm a (crossingClusterVertices (openEdges a) U) w w / 2 -
        cubeCoarsePairing (openEdges a) U q w) / U.latticeVolume := by
  obtain ⟨u, hu, hmin⟩ := exists_envCubeHarmonic_minimizer a U (cubeCoarsePairing (openEdges a) U q)
    (fun v hv => cubeCoarsePairing_eq_zero_of_envForm hd hP hU q hv)
  have hvol := U.latticeVolume_pos
  set f : envCubeHarmonic a U → ℝ := fun w =>
    (envForm a (crossingClusterVertices (openEdges a) U) w w / 2 -
      cubeCoarsePairing (openEdges a) U q w) / U.latticeVolume with hf
  have hμ : envCubeMu a U q = ⨅ w, f w := rfl
  have hle : ∀ w, f ⟨u, hu⟩ ≤ f w :=
    fun w => div_le_div_of_nonneg_right ((hmin w.1 w.2).2) hvol.le
  have hfw : f ⟨w, hw⟩ = (envForm a (crossingClusterVertices (openEdges a) U) w w / 2 -
      cubeCoarsePairing (openEdges a) U q w) / U.latticeVolume := rfl
  rw [hμ, ← hfw]
  exact ciInf_le ⟨f ⟨u, hu⟩, by rintro _ ⟨v, rfl⟩; exact hle v⟩ _

/-- `ν(U, p)` is at least the value of any competitor. -/
theorem le_envCubeNu (a : Environment d lam) {U : TriadicCube d} (p : Fin d → ℝ)
    {w : CubeFun (openEdges a) U} (hw : w ∈ envCubeHarmonic a U) :
    (-(envForm a (crossingClusterVertices (openEdges a) U) w w / 2) +
      envFlux a (crossingClusterVertices (openEdges a) U) p w) / U.latticeVolume ≤
        envCubeNu a U p := by
  obtain ⟨v, hv, hmin⟩ := exists_envCubeHarmonic_minimizer a U
    (envFlux a (crossingClusterVertices (openEdges a) U) p)
    (fun w hw => envFlux_eq_zero_of_envForm p hw)
  have hvol := U.latticeVolume_pos
  set f : envCubeHarmonic a U → ℝ := fun w =>
    (-(envForm a (crossingClusterVertices (openEdges a) U) w w / 2) +
      envFlux a (crossingClusterVertices (openEdges a) U) p w) / U.latticeVolume with hf
  have hν : envCubeNu a U p = ⨆ w, f w := rfl
  have hle : ∀ w, f w ≤ f ⟨v, hv⟩ := by
    intro w
    refine div_le_div_of_nonneg_right ?_ hvol.le
    linarith [(hmin w.1 w.2).2]
  have hfw : f ⟨w, hw⟩ = (-(envForm a (crossingClusterVertices (openEdges a) U) w w / 2) +
      envFlux a (crossingClusterVertices (openEdges a) U) p w) / U.latticeVolume := rfl
  rw [hν, ← hfw]
  exact le_ciSup ⟨f ⟨v, hv⟩, by rintro _ ⟨v', rfl⟩; exact hle v'⟩ _

/-- The zero function is harmonic. -/
theorem zero_mem_envCubeHarmonic {a : Environment d lam} {U : TriadicCube d} :
    (0 : CubeFun (openEdges a) U) ∈ envCubeHarmonic a U :=
  (envCubeHarmonic a U).zero_mem

/-- `μ(U, q) ≤ 0`, by comparison with the zero function. -/
theorem envCubeMu_nonpos (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) : envCubeMu a U q ≤ 0 := by
  have h := envCubeMu_le hd hP hU q (zero_mem_envCubeHarmonic (a := a) (U := U))
  simpa using h

/-- Expansion of the weighted energy of a difference. -/
theorem envForm_sub_sub (a : Environment d lam) {S : Finset (Vertex d)} (u w : FiniteClusterFun S) :
    envForm a S (w - u) (w - u) = envForm a S w w - 2 * envForm a S w u + envForm a S u u := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [envForm_symm a S u w]
  ring

/-- **Second variation for `μ`** (AD18.tex, Lemma 4.2, (4.4)). -/
theorem envCubeMu_mul_latticeVolume_add_envForm_sub (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) {u : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U q w)
    {w : CubeFun (openEdges a) U} (hw : w ∈ envCubeHarmonic a U) :
    envCubeMu a U q * U.latticeVolume +
        envForm a (crossingClusterVertices (openEdges a) U) (w - u) (w - u) / 2 =
      envForm a (crossingClusterVertices (openEdges a) U) w w / 2 -
        cubeCoarsePairing (openEdges a) U q w := by
  obtain ⟨u', hu', hvar', hμ'⟩ := exists_envCubeMu_minimizer hd hP hU q
  have h1 := hvar u' hu'
  have h2 := hvar' u hu
  have h3 := hvar u hu
  have h4 := hvar' u' hu'
  have h5 := hvar w hw
  have hs := envForm_symm a (crossingClusterVertices (openEdges a) U) u' u
  have hμ : envCubeMu a U q * U.latticeVolume =
      envForm a (crossingClusterVertices (openEdges a) U) u' u' / 2 -
        cubeCoarsePairing (openEdges a) U q u' := by
    rw [hμ', div_mul_cancel₀ _ U.latticeVolume_pos.ne']
  rw [hμ, envForm_sub_sub]
  linarith

/-- The value of `μ(U, q)` at any solution of the first variation equation. -/
theorem envCubeMu_mul_latticeVolume_eq (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) {u : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U q w) :
    envCubeMu a U q * U.latticeVolume =
      -(envForm a (crossingClusterVertices (openEdges a) U) u u / 2) := by
  have h := envCubeMu_mul_latticeVolume_add_envForm_sub hd hP hU q hu hvar hu
  have h3 := hvar u hu
  simp only [sub_self, map_zero, zero_div, add_zero] at h
  linarith

/-- `μ` is minus half the weighted energy, per vertex, of any solution of its first variation
equation. -/
theorem envCubeMu_eq_of_forall_envForm_eq (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {q : Fin d → ℝ} {u : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U q w) :
    envCubeMu a U q =
      -(envForm a (crossingClusterVertices (openEdges a) U) u u / 2) / U.latticeVolume := by
  rw [← envCubeMu_mul_latticeVolume_eq hd hP hU q hu hvar,
    mul_div_cancel_right₀ _ U.latticeVolume_pos.ne']

/-- **Second variation for `ν`** (AD18.tex, Lemma 4.2, (4.6)). -/
theorem envFlux_sub_add_envForm_sub (a : Environment d lam) {U : TriadicCube d} (p : Fin d → ℝ)
    {v : CubeFun (openEdges a) U} (hv : v ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) p w)
    {w : CubeFun (openEdges a) U} (hw : w ∈ envCubeHarmonic a U) :
    -(envForm a (crossingClusterVertices (openEdges a) U) w w / 2) +
        envFlux a (crossingClusterVertices (openEdges a) U) p w +
        envForm a (crossingClusterVertices (openEdges a) U) (w - v) (w - v) / 2 =
      envCubeNu a U p * U.latticeVolume := by
  obtain ⟨v', hv', hvar', hν'⟩ := exists_envCubeNu_maximizer a (U := U) p
  have h1 := hvar v' hv'
  have h2 := hvar' v hv
  have h3 := hvar v hv
  have h4 := hvar' v' hv'
  have h5 := hvar w hw
  have hs := envForm_symm a (crossingClusterVertices (openEdges a) U) v' v
  have hν : envCubeNu a U p * U.latticeVolume =
      -(envForm a (crossingClusterVertices (openEdges a) U) v' v' / 2) +
        envFlux a (crossingClusterVertices (openEdges a) U) p v' := by
    rw [hν', div_mul_cancel₀ _ U.latticeVolume_pos.ne']
  rw [hν, envForm_sub_sub]
  linarith

/-- The value of `ν(U, p)` at any solution of the first variation equation. -/
theorem envCubeNu_mul_latticeVolume_eq (a : Environment d lam) {U : TriadicCube d}
    (p : Fin d → ℝ) {v : CubeFun (openEdges a) U} (hv : v ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) p w) :
    envCubeNu a U p * U.latticeVolume =
      envForm a (crossingClusterVertices (openEdges a) U) v v / 2 := by
  have h := envFlux_sub_add_envForm_sub a p hv hvar hv
  have h3 := hvar v hv
  simp only [sub_self, map_zero, zero_div, add_zero] at h
  linarith

/-- `ν` is half the weighted energy, per vertex, of any solution of its first variation
equation. -/
theorem envCubeNu_eq_of_forall_envForm_eq (a : Environment d lam) {U : TriadicCube d}
    {p : Fin d → ℝ} {v : CubeFun (openEdges a) U} (hv : v ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) p w) :
    envCubeNu a U p =
      envForm a (crossingClusterVertices (openEdges a) U) v v / 2 / U.latticeVolume := by
  rw [← envCubeNu_mul_latticeVolume_eq a p hv hvar,
    mul_div_cancel_right₀ _ U.latticeVolume_pos.ne']

/-- **The comparison identity** (AD18.tex, (4.8)). -/
theorem envCubeNu_sub_envCubeMu_eq (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p q : Fin d → ℝ) {u v : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U)
    (hvar_u : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U q w)
    (hv : v ∈ envCubeHarmonic a U)
    (hvar_v : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) p w) :
    envCubeNu a U p * U.latticeVolume - envCubeMu a U q * U.latticeVolume -
        cubeCoarsePairing (openEdges a) U q v =
      envForm a (crossingClusterVertices (openEdges a) U) (v - u) (v - u) / 2 := by
  have h1 := envCubeMu_mul_latticeVolume_add_envForm_sub hd hP hU q hu hvar_u hv
  have h2 := envCubeNu_mul_latticeVolume_eq a p hv hvar_v
  linarith

/-- The weighted flux pairing is linear in the slope. -/
theorem envFlux_smul_add_smul (a : Environment d lam) (S : Finset (Vertex d)) (p q : Fin d → ℝ)
    (c₁ c₂ : ℝ) (w : FiniteClusterFun S) :
    envFlux a S (c₁ • p + c₂ • q) w = c₁ * envFlux a S p w + c₂ * envFlux a S q w := by
  simp only [envFlux_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [sum_smul_add_smul_mul p q (fun i => (x.1 i : ℝ) - y.1 i)]
  ring

/-- **`μ` is a quadratic form in the slope** on resolved cubes on the partition event. -/
theorem envCubeMu_smul_add_smul (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q r : Fin d → ℝ) (c₁ c₂ : ℝ) :
    envCubeMu a U (c₁ • q + c₂ • r) = c₁ ^ 2 * envCubeMu a U q + c₂ ^ 2 * envCubeMu a U r +
      c₁ * c₂ * (envCubeMu a U (q + r) - envCubeMu a U q - envCubeMu a U r) := by
  obtain ⟨uq, huq, hsq, -⟩ := exists_envCubeMu_minimizer hd hP hU q
  obtain ⟨ur, hur, hsr, -⟩ := exists_envCubeMu_minimizer hd hP hU r
  have hμ : ∀ c₁ c₂ : ℝ, envCubeMu a U (c₁ • q + c₂ • r) =
      -(envForm a (crossingClusterVertices (openEdges a) U) (c₁ • uq + c₂ • ur)
        (c₁ • uq + c₂ • ur) / 2) / U.latticeVolume := by
    intro c₁ c₂
    refine envCubeMu_eq_of_forall_envForm_eq hd hP hU
      (Submodule.add_mem _ (Submodule.smul_mem _ c₁ huq) (Submodule.smul_mem _ c₂ hur))
      fun w hw => ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hsq w hw, hsr w hw,
      cubeCoarsePairing_smul_add_smul]
  have e1 := hμ 1 0
  have e2 := hμ 0 1
  have e3 := hμ 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at e1 e2 e3
  have hvol := U.latticeVolume_pos
  rw [hμ c₁ c₂, e1, e2, e3]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [envForm_symm a (crossingClusterVertices (openEdges a) U) ur uq]
  field_simp
  ring

/-- **`ν` is a quadratic form in the slope.** -/
theorem envCubeNu_smul_add_smul (a : Environment d lam) (U : TriadicCube d) (p q : Fin d → ℝ)
    (c₁ c₂ : ℝ) :
    envCubeNu a U (c₁ • p + c₂ • q) = c₁ ^ 2 * envCubeNu a U p + c₂ ^ 2 * envCubeNu a U q +
      c₁ * c₂ * (envCubeNu a U (p + q) - envCubeNu a U p - envCubeNu a U q) := by
  obtain ⟨vp, hvp, hsp, -⟩ := exists_envCubeNu_maximizer a (U := U) p
  obtain ⟨vq, hvq, hsq, -⟩ := exists_envCubeNu_maximizer a (U := U) q
  have hν : ∀ c₁ c₂ : ℝ, envCubeNu a U (c₁ • p + c₂ • q) =
      envForm a (crossingClusterVertices (openEdges a) U) (c₁ • vp + c₂ • vq)
        (c₁ • vp + c₂ • vq) / 2 / U.latticeVolume := by
    intro c₁ c₂
    refine envCubeNu_eq_of_forall_envForm_eq a
      (Submodule.add_mem _ (Submodule.smul_mem _ c₁ hvp) (Submodule.smul_mem _ c₂ hvq))
      fun w hw => ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hsp w hw, hsq w hw,
      envFlux_smul_add_smul]
  have e1 := hν 1 0
  have e2 := hν 0 1
  have e3 := hν 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at e1 e2 e3
  have hvol := U.latticeVolume_pos
  rw [hν c₁ c₂, e1, e2, e3]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [envForm_symm a (crossingClusterVertices (openEdges a) U) vq vp]
  field_simp
  ring

end Rigidity.Conductance
