import PercolationClusterHomogenization.Proofs.Conductance.CubeVariations
import PercolationClusterHomogenization.Proofs.Cluster.GeneralFieldPairing

/-!
# Quadratic minimization against a field pairing and a flux pairing, with conductances

The weighted version of the first half of `Proofs/Cluster/GeneralFieldPairing.lean`
(`cubeFieldPairing_eq_zero_of_cubeForm`, `cubeMuGen`, `cubeMuGen_eq_of_variation`,
`exists_cubeMuGen_variation`, `cubeFieldPairing_eq_cubeMuGen`), used in the proof of the
flatness of `ν` (Armstrong and Dario, Section 5). For a lattice edge field `g` the pairing
`ℓ_g u = ∑_{x ∈ U} ∑_i 1{x + e_i ∈ U} g(x, i) ([u](x + e_i) - [u](x))` with the gradient of the
coarsening does not involve the conductances, so `cubeFieldPairing (openEdges a) U g` is used as
it is; the Dirichlet form is `envForm a (crossingClusterVertices (openEdges a) U)`, the flux
pairing is `envFlux`, and the harmonic functions are `envCubeHarmonic a U`. Set
`μ_{g,p}(U) = inf_{w ∈ A_*(U)} |U|⁻¹ (B_a(w, w)/2 - ℓ_g w - F_p w)` (`envCubeMuGen`).

* On the partition event and for a resolved cube, `ℓ_g` vanishes on the functions of zero
  weighted energy (`cubeFieldPairing_eq_zero_of_envForm`), the first variation
  `B_a(w, u) = ℓ_g w + F_p w` (`w ∈ A_*(U)`) has a solution, and the infimum is attained at every
  solution (`envCubeMuGen_eq_of_variation`).
* **Polarization** (`cubeFieldPairing_eq_envCubeMuGen`). If `u` solves the first variation of
  `μ_{g',p'}`, then for every field `g`, `ℓ_g u = -|U| (μ_{g+g',p'} - μ_{g,0} - μ_{g',p'})`.

The proofs are those of the unit statements; the statements are the unit ones with `cubeForm`,
`cubeHarmonic`, `cubeFluxPairing` replaced by `envForm a (crossingClusterVertices (openEdges a) U)`,
`envCubeHarmonic a U`, `envFlux a (crossingClusterVertices (openEdges a) U)`; no constant changes,
since no energy bound is used. The conductances enter only through `envForm_symm`,
`envForm_self_nonneg` and `envFlux_eq_zero_of_envForm`.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The flux pairing with the zero slope vanishes. -/
theorem envFlux_zero_slope (a : Environment d lam) (S : Finset (Vertex d))
    (u : FiniteClusterFun S) : envFlux a S 0 u = 0 := by
  rw [envFlux_apply]
  simp

/-- The field pairing vanishes on the functions of zero weighted energy
(`cubeFieldPairing_eq_zero_of_cubeForm`). -/
theorem cubeFieldPairing_eq_zero_of_envForm (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} (hU : PartitionResolved (openEdges a) U)
    (g : Vertex d → Fin d → ℝ) {u : CubeFun (openEdges a) U}
    (h : envForm a (crossingClusterVertices (openEdges a) U) u u = 0) :
    cubeFieldPairing (openEdges a) U g u = 0 := by
  rw [cubeFieldPairing_apply]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hxi
  · have hxU : x ∈ U.vertices := (U.mem_toIntegerCube_vertices x).1 hx
    have hxiU : x + LatticeProb.unit i ∈ U.vertices := (U.mem_toIntegerCube_vertices _).1 hxi
    rw [envCubeExtend_eq_of_envForm_self_eq_zero hd hP hU h
      (partitionAnchor_mem_crossingCluster_of_resolved hd hP hU hxiU)
      (partitionAnchor_mem_crossingCluster_of_resolved hd hP hU hxU)]
    ring
  · rfl

/-- The quantity `μ_{g,p}(U) = inf_{w ∈ A_*(U)} |U|⁻¹ (B_a(w, w)/2 - ℓ_g w - F_p w)` with
conductances (`cubeMuGen`). -/
noncomputable def envCubeMuGen (a : Environment d lam) (U : TriadicCube d)
    (g : Vertex d → Fin d → ℝ) (p : Fin d → ℝ) : ℝ :=
  ⨅ u : envCubeHarmonic a U,
    (envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
      (cubeFieldPairing (openEdges a) U g u +
        envFlux a (crossingClusterVertices (openEdges a) U) p u)) / U.latticeVolume

/-- **The infimum is attained at every solution of the first variation**
(`cubeMuGen_eq_of_variation`). -/
theorem envCubeMuGen_eq_of_variation {a : Environment d lam} {U : TriadicCube d}
    (g : Vertex d → Fin d → ℝ) (p : Fin d → ℝ) {u : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U)
    (hfv : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeFieldPairing (openEdges a) U g w +
          envFlux a (crossingClusterVertices (openEdges a) U) p w) :
    envCubeMuGen a U g p =
      (envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
        (cubeFieldPairing (openEdges a) U g u +
          envFlux a (crossingClusterVertices (openEdges a) U) p u)) / U.latticeVolume := by
  set C := crossingClusterVertices (openEdges a) U
  set Λ : Module.Dual ℝ (CubeFun (openEdges a) U) :=
    cubeFieldPairing (openEdges a) U g + envFlux a C p with hΛ
  have hmin : ∀ w ∈ envCubeHarmonic a U,
      envForm a C u u / 2 - Λ u ≤ envForm a C w w / 2 - Λ w := fun w hw =>
    LinearMap.BilinForm.quadratic_le_of_apply_eq
      ((envForm a C).compl₁₂ (envCubeHarmonic a U).subtype (envCubeHarmonic a U).subtype)
      (fun u w => envForm_symm a C (u : CubeFun (openEdges a) U) w)
      (fun v => envForm_self_nonneg a C (v : CubeFun (openEdges a) U))
      (Λ.comp (envCubeHarmonic a U).subtype)
      (u := ⟨u, hu⟩) (fun w' => hfv w'.1 w'.2) ⟨w, hw⟩
  have hvol := U.latticeVolume_pos
  set f : envCubeHarmonic a U → ℝ := fun w =>
    (envForm a C w w / 2 -
      (cubeFieldPairing (openEdges a) U g w + envFlux a C p w)) / U.latticeVolume with hf
  have hμ : envCubeMuGen a U g p = ⨅ w, f w := rfl
  have hle : ∀ w, (envForm a C u u / 2 -
      (cubeFieldPairing (openEdges a) U g u + envFlux a C p u)) / U.latticeVolume ≤ f w :=
    fun w => div_le_div_of_nonneg_right (hmin w.1 w.2) hvol.le
  have hfu : f ⟨u, hu⟩ = (envForm a C u u / 2 -
      (cubeFieldPairing (openEdges a) U g u + envFlux a C p u)) / U.latticeVolume := rfl
  rw [hμ]
  apply le_antisymm
  · rw [← hfu]
    exact ciInf_le ⟨f ⟨u, hu⟩, by rintro _ ⟨w, rfl⟩; rw [hfu]; exact hle w⟩ _
  · exact le_ciInf hle

/-- On the partition event and for a resolved cube, the first variation of `μ_{g,p}` has a
solution (`exists_cubeMuGen_variation`). -/
theorem exists_envCubeMuGen_variation (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (g : Vertex d → Fin d → ℝ) (p : Fin d → ℝ) :
    ∃ u ∈ envCubeHarmonic a U, ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeFieldPairing (openEdges a) U g w +
          envFlux a (crossingClusterVertices (openEdges a) U) p w := by
  obtain ⟨u, hu, hmin⟩ := exists_envCubeHarmonic_minimizer a U
    (cubeFieldPairing (openEdges a) U g + envFlux a (crossingClusterVertices (openEdges a) U) p)
    (fun v hv => by
      rw [LinearMap.add_apply, cubeFieldPairing_eq_zero_of_envForm hd hP hU g hv,
        envFlux_eq_zero_of_envForm p hv, add_zero])
  exact ⟨u, hu, fun w hw => (hmin w hw).1⟩

/-- **Polarization** (`cubeFieldPairing_eq_cubeMuGen`). If `u ∈ A_*(U)` solves the first variation
of `μ_{g',p'}`, then for every field `g`, `ℓ_g u = -|U| (μ_{g+g',p'} - μ_{g,0} - μ_{g',p'})`. -/
theorem cubeFieldPairing_eq_envCubeMuGen (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {g' : Vertex d → Fin d → ℝ} {p' : Fin d → ℝ}
    {u : CubeFun (openEdges a) U} (hu : u ∈ envCubeHarmonic a U)
    (hfv : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeFieldPairing (openEdges a) U g' w +
          envFlux a (crossingClusterVertices (openEdges a) U) p' w)
    (g : Vertex d → Fin d → ℝ) :
    cubeFieldPairing (openEdges a) U g u = -U.latticeVolume *
      (envCubeMuGen a U (g + g') p' - envCubeMuGen a U g 0 - envCubeMuGen a U g' p') := by
  set C := crossingClusterVertices (openEdges a) U
  obtain ⟨v, hv, hfvv⟩ := exists_envCubeMuGen_variation hd hP hU g 0
  have hvu : v + u ∈ envCubeHarmonic a U := add_mem hv hu
  have hfvs : ∀ w ∈ envCubeHarmonic a U, envForm a C w (v + u) =
      cubeFieldPairing (openEdges a) U (g + g') w + envFlux a C p' w := by
    intro w hw
    rw [map_add, hfvv w hw, hfv w hw, cubeFieldPairing_add, envFlux_zero_slope]
    ring
  have h1 := envCubeMuGen_eq_of_variation g 0 hv hfvv
  have h2 := envCubeMuGen_eq_of_variation g' p' hu hfv
  have h3 := envCubeMuGen_eq_of_variation (g + g') p' hvu hfvs
  have hvuB := hfv v hv
  have hsymm := envForm_symm a C u v
  have hexp : envForm a C (v + u) (v + u) = envForm a C v v + envForm a C v u +
      (envForm a C u v + envForm a C u u) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [envFlux_zero_slope] at h1
  rw [h1, h2, h3, hexp, cubeFieldPairing_add, map_add, map_add, map_add]
  have hvol := U.latticeVolume_pos.ne'
  have key : ∀ A B C : ℝ, -U.latticeVolume *
      (A / U.latticeVolume - B / U.latticeVolume - C / U.latticeVolume) = -(A - B - C) := by
    intro A B C
    field_simp
  rw [key]
  linear_combination (1 / 2 : ℝ) * hsymm + hvuB

end Rigidity.Conductance
