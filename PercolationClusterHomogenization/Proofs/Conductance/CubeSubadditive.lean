import PercolationClusterHomogenization.Proofs.Conductance.CubeVariations
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeSubadditive

/-!
# Restriction to subcubes and subadditivity of the weighted cube formulas

The weighted analogues of `CubeSubcubes.lean` and `CubeSubadditive.lean` of the unit-conductance
library, with the form `envForm`, the flux `envFlux` and the quantities `envCubeMu`, `envCubeNu`.
The geometry of subcubes, the nesting of crossing clusters, the coarsening and the coarse pairing
do not depend on the conductances and are reused as they are.

On the partition event, the restriction of a function of `A_*(U)` to the cluster of a resolved
subcube `V ⊆ U` lies in `A_*(V)` (`cubeRestrictExt_mem_envCubeHarmonic`: the conductances
vanish across non-occupied pairs, so the operator at a vertex of `C_*(V)` only sees `C_*(V)`), and
the weighted energies of the restrictions to the clusters of distinct subcubes of the same scale
add up to at most the energy on `C_*(U)` (`sum_envForm_restrictExt_le`: the summands are
nonnegative). Testing the definitions of `μ(V, q)` and `ν(V, p)` with these restrictions gives the
deterministic parts of Lemma 4.8 of Armstrong and Dario, (4.32) and (4.33), with the error terms
over the exceptional edges kept explicit (`sum_envCubeMu_subcubes_le`,
`envCubeNu_le_sum_subcubes`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Membership in the space of harmonic functions on the crossing cluster of a cube. -/
theorem mem_envCubeHarmonic {a : Environment d lam} {U : TriadicCube d}
    {u : CubeFun (openEdges a) U} :
    u ∈ envCubeHarmonic a U ↔
      ∀ x : ↥(crossingClusterVertices (openEdges a) U), U.IsLatticeInterior x.1 →
        envOperatorAt a (crossingClusterVertices (openEdges a) U) x u = 0 := by
  simp only [envCubeHarmonic, Submodule.mem_iInf, LinearMap.mem_ker]

/-- **Restriction preserves harmonicity.** The restriction of a function of `A_*(U)` to the
cluster of a subcube whose cluster lies in that of `U` is in `A_*(V)`. -/
theorem cubeRestrictExt_mem_envCubeHarmonic {a : Environment d lam} {U V : TriadicCube d}
    (hVU : V.vertices ⊆ U.vertices)
    (hsub : crossingClusterVertices (openEdges a) V ⊆ crossingClusterVertices (openEdges a) U)
    {u : CubeFun (openEdges a) U} (hu : u ∈ envCubeHarmonic a U) :
    cubeRestrictExt V u ∈ envCubeHarmonic a V := by
  rw [mem_envCubeHarmonic]
  intro y hint
  have hyU : y.1 ∈ crossingClusterVertices (openEdges a) U := hsub y.2
  have hintU : U.IsLatticeInterior y.1 := fun z hz => hVU (hint z hz)
  have h0 := mem_envCubeHarmonic.1 hu ⟨y.1, hyU⟩ hintU
  rw [envOperatorAt_apply] at h0 ⊢
  set c := cubeExtend (openEdges a) U u y.1 with hc
  have hcV : cubeRestrictExt V u y = c := rfl
  have hcU : u ⟨y.1, hyU⟩ = c := by
    rw [hc, cubeExtend_apply_of_mem u hyU]
  set F : Vertex d → ℝ → ℝ := fun z t => edgeConductance a y.1 z * (c - t) with hF
  have eV : ∑ z : ↥(crossingClusterVertices (openEdges a) V),
      edgeConductance a y.1 z.1 * (cubeRestrictExt V u y - cubeRestrictExt V u z) =
        ∑ z ∈ crossingClusterVertices (openEdges a) V,
          F z (cubeExtend (openEdges a) U u z) := by
    rw [hcV, ← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) V)]
    rfl
  have eU : ∑ z : ↥(crossingClusterVertices (openEdges a) U),
      edgeConductance a y.1 z.1 * (u ⟨y.1, hyU⟩ - u z) =
        ∑ z ∈ crossingClusterVertices (openEdges a) U,
          F z (cubeExtend (openEdges a) U u z) := by
    rw [hcU, ← sum_cubeFun_eq u F]
  have esub : ∑ z ∈ crossingClusterVertices (openEdges a) V,
      F z (cubeExtend (openEdges a) U u z) =
      ∑ z ∈ crossingClusterVertices (openEdges a) U, F z (cubeExtend (openEdges a) U u z) := by
    refine Finset.sum_subset hsub fun z _ hzV => ?_
    have hno : ¬ (openGraph (openEdges a)).Adj y.1 z := fun hyz =>
      hzV (mem_crossingClusterVertices.2 (mem_crossingCluster_of_adj
        (mem_crossingClusterVertices.1 y.2) (hint z (openGraph_le (openEdges a) hyz)) hyz))
    have h := edgeConductance_eq_ite_openGraph a y.1 z
    rw [if_neg hno] at h
    simp only [hF, h, zero_mul]
  rw [eV, esub, ← eU]
  exact h0

/-- The weighted energy of a function on the cluster, as a sum over the cluster as a finite
set. -/
theorem envForm_self_eq_sum {a : Environment d lam} {U : TriadicCube d}
    (u : CubeFun (openEdges a) U) :
    envForm a (crossingClusterVertices (openEdges a) U) u u = (1 / 2 : ℝ) *
      ∑ x ∈ crossingClusterVertices (openEdges a) U, ∑ y ∈ crossingClusterVertices (openEdges a) U,
        (cubeExtend (openEdges a) U u x - cubeExtend (openEdges a) U u y) *
          edgeConductance a x y *
          (cubeExtend (openEdges a) U u x - cubeExtend (openEdges a) U u y) := by
  rw [envForm_apply]
  congr 1
  rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) U)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) U)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cubeExtend_apply_of_mem u x.2, cubeExtend_apply_of_mem u y.2]

/-- **Weighted energies of restrictions add up to at most the energy.** -/
theorem sum_envForm_restrictExt_le {a : Environment d lam} {U : TriadicCube d} {n : ℕ}
    (T : Finset (TriadicCube d)) (hT : T ⊆ U.subcubesAt n)
    (hsubU : ∀ V ∈ T,
      crossingClusterVertices (openEdges a) V ⊆ crossingClusterVertices (openEdges a) U)
    (u : CubeFun (openEdges a) U) :
    ∑ V ∈ T, envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V u) (cubeRestrictExt V u) ≤
      envForm a (crossingClusterVertices (openEdges a) U) u u := by
  set G : Vertex d → Vertex d → ℝ := fun x y =>
    (cubeExtend (openEdges a) U u x - cubeExtend (openEdges a) U u y) *
      edgeConductance a x y *
      (cubeExtend (openEdges a) U u x - cubeExtend (openEdges a) U u y) with hG
  have hG0 : ∀ x y, 0 ≤ G x y := fun x y => by
    have h : G x y = edgeConductance a x y *
        (cubeExtend (openEdges a) U u x - cubeExtend (openEdges a) U u y) ^ 2 := by
      simp only [hG]
      ring
    rw [h]
    exact mul_nonneg (edgeConductance_mem_Icc a x y).1 (sq_nonneg _)
  have hV : ∀ V ∈ T, envForm a (crossingClusterVertices (openEdges a) V)
      (cubeRestrictExt V u) (cubeRestrictExt V u) =
      (1 / 2 : ℝ) * ∑ x ∈ crossingClusterVertices (openEdges a) V,
        ∑ y ∈ crossingClusterVertices (openEdges a) V, G x y := by
    intro V _
    rw [envForm_apply]
    congr 1
    rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) V)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) V)]
    rfl
  rw [Finset.sum_congr rfl hV, ← Finset.mul_sum, envForm_self_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ V ∈ T, ∑ x ∈ crossingClusterVertices (openEdges a) V,
        ∑ y ∈ crossingClusterVertices (openEdges a) V, G x y
      ≤ ∑ V ∈ T, ∑ x ∈ crossingClusterVertices (openEdges a) V,
          ∑ y ∈ crossingClusterVertices (openEdges a) U, G x y :=
        Finset.sum_le_sum fun V hV => Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (hsubU V hV) fun y _ _ => hG0 x y
    _ = ∑ x ∈ T.biUnion (fun V => crossingClusterVertices (openEdges a) V),
          ∑ y ∈ crossingClusterVertices (openEdges a) U, G x y :=
        (Finset.sum_biUnion (pairwiseDisjoint_crossingClusterVertices U n T hT)).symm
    _ ≤ ∑ x ∈ crossingClusterVertices (openEdges a) U,
          ∑ y ∈ crossingClusterVertices (openEdges a) U, G x y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun y _ => hG0 x y
        intro x hx
        obtain ⟨V, hV, hxV⟩ := Finset.mem_biUnion.1 hx
        exact hsubU V hV hxV

/-- **Subadditivity of `μ`** (AD18.tex, Lemma 4.8, (4.32), with the error term over the
exceptional lattice edges). -/
theorem sum_envCubeMu_subcubes_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {n : ℕ} (hn : n ≤ U.scale) (q : Fin d → ℝ) :
    ∃ u ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w u =
          cubeCoarsePairing (openEdges a) U q w) ∧
      ∑ x ∈ U.toIntegerCube.vertices,
          (if PartitionResolved (openEdges a) (triadicCubeAt n x)
            then envCubeMu a (triadicCubeAt n x) q else 0) ≤
        envCubeMu a U q * U.latticeVolume + ∑ x ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
          (if x + LatticeProb.unit i ∈ U.toIntegerCube.vertices ∧
              ¬ (PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
                x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices) then
            q i * (cubeCoarsen (openEdges a) U u (x + LatticeProb.unit i) -
              cubeCoarsen (openEdges a) U u x) else 0) := by
  obtain ⟨u, hu, hvar, hμ⟩ := exists_envCubeMu_minimizer hd hP hU q
  refine ⟨u, hu, hvar, ?_⟩
  set S := U.subcubesAt n
  set T := U.resolvedSubcubesAt (openEdges a) n
  set D : Vertex d → Fin d → ℝ := fun x i =>
    q i * (cubeCoarsen (openEdges a) U u (x + LatticeProb.unit i) -
      cubeCoarsen (openEdges a) U u x) with hD
  have hL : ∑ x ∈ U.toIntegerCube.vertices,
      (if PartitionResolved (openEdges a) (triadicCubeAt n x)
        then envCubeMu a (triadicCubeAt n x) q else 0) =
      ∑ V ∈ T, V.latticeVolume * envCubeMu a V q :=
    sum_vertices_ite_triadicCubeAt_eq hn (fun V => envCubeMu a V q)
  -- testing `μ(V, q)` with the restriction of `u`
  have hV : ∀ V ∈ T, V.latticeVolume * envCubeMu a V q ≤
      envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V u) (cubeRestrictExt V u) / 2 -
        cubeCoarsePairing (openEdges a) V q (cubeRestrictExt V u) := by
    intro V hVT
    obtain ⟨hVS, hVres⟩ := mem_resolvedSubcubesAt.1 hVT
    have hVU := TriadicCube.subset_of_mem_subcubesAt hn hVS
    have hmem : cubeRestrictExt V u ∈ envCubeHarmonic a V :=
      cubeRestrictExt_mem_envCubeHarmonic hVU
        (crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hVT) hu
    have h := envCubeMu_le hd hP hVres q hmem
    rw [le_div_iff₀ V.latticeVolume_pos] at h
    linarith
  -- the coarse pairings of the restrictions
  have hpair : ∑ V ∈ T, cubeCoarsePairing (openEdges a) V q (cubeRestrictExt V u) =
      ∑ x ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
        (if PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
          x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices then D x i
          else 0) := by
    rw [sum_resolvedSubcubesAt]
    have e1 : ∀ V ∈ S, (if PartitionResolved (openEdges a) V then
        cubeCoarsePairing (openEdges a) V q (cubeRestrictExt V u) else 0) =
        ∑ x ∈ V.toIntegerCube.vertices, ∑ i : Fin d,
          (if PartitionResolved (openEdges a) V ∧
            x + LatticeProb.unit i ∈ V.toIntegerCube.vertices then D x i else 0) := by
      intro V _
      split_ifs with hres
      · rw [cubeCoarsePairing_restrictExt hd hP hres]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [hres, true_and, hD]
      · simp [hres]
    rw [Finset.sum_congr rfl e1,
      ← sum_triadicCubeAt_eq hn (fun V x => ∑ i : Fin d,
        (if PartitionResolved (openEdges a) V ∧
          x + LatticeProb.unit i ∈ V.toIntegerCube.vertices then D x i else 0))]
  have hBU := sum_envForm_restrictExt_le (a := a) T (Finset.filter_subset _ _)
    (fun V hV => crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hV) u
  have hℓU : cubeCoarsePairing (openEdges a) U q u =
      ∑ x ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
        (if x + LatticeProb.unit i ∈ U.toIntegerCube.vertices then D x i else 0) := by
    rw [cubeCoarsePairing_apply]
    rfl
  have hsplit : ∀ x ∈ U.toIntegerCube.vertices, ∀ i : Fin d,
      (if x + LatticeProb.unit i ∈ U.toIntegerCube.vertices then D x i else 0) =
      (if PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
        x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices then D x i
        else 0) +
      (if x + LatticeProb.unit i ∈ U.toIntegerCube.vertices ∧
        ¬ (PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
          x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices) then D x i
        else 0) := by
    intro x hx i
    have hsub := triadicCubeAt_subset hn ((U.mem_toIntegerCube_vertices x).1 hx)
    by_cases h1 : PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
        x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices
    · have h2 : x + LatticeProb.unit i ∈ U.toIntegerCube.vertices :=
        (U.mem_toIntegerCube_vertices _).2
          (hsub (((triadicCubeAt n x).mem_toIntegerCube_vertices _).1 h1.2))
      simp [h1, h2]
    · by_cases h2 : x + LatticeProb.unit i ∈ U.toIntegerCube.vertices <;> simp [h1, h2]
  have hℓsplit : cubeCoarsePairing (openEdges a) U q u =
      ∑ V ∈ T, cubeCoarsePairing (openEdges a) V q (cubeRestrictExt V u) +
      ∑ x ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
        (if x + LatticeProb.unit i ∈ U.toIntegerCube.vertices ∧
          ¬ (PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
            x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices) then D x i
          else 0) := by
    rw [hℓU, hpair, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsplit x hx i
  have hμU : envCubeMu a U q * U.latticeVolume =
      envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
        cubeCoarsePairing (openEdges a) U q u := by
    rw [hμ, div_mul_cancel₀ _ U.latticeVolume_pos.ne']
  rw [hL]
  have hsumV := Finset.sum_le_sum hV
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsumV
  linarith

/-- The weighted flux pairing as a sum over the cluster as a finite set. -/
theorem envFlux_eq_sum {a : Environment d lam} {U : TriadicCube d} (p : Fin d → ℝ)
    (u : CubeFun (openEdges a) U) :
    envFlux a (crossingClusterVertices (openEdges a) U) p u = (1 / 2 : ℝ) *
      ∑ x ∈ crossingClusterVertices (openEdges a) U, ∑ y ∈ crossingClusterVertices (openEdges a) U,
        (∑ i, p i * ((x i : ℝ) - y i)) * edgeConductance a x y *
          (cubeExtend (openEdges a) U u x - cubeExtend (openEdges a) U u y) := by
  rw [envFlux_apply]
  congr 1
  rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) U)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) U)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cubeExtend_apply_of_mem u x.2, cubeExtend_apply_of_mem u y.2]

/-- The weighted flux term of an ordered pair of vertices. -/
noncomputable def envFluxTerm (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ)
    (v : CubeFun (openEdges a) U) (x y : Vertex d) : ℝ :=
  (∑ i, p i * ((x i : ℝ) - y i)) * edgeConductance a x y *
    (cubeExtend (openEdges a) U v x - cubeExtend (openEdges a) U v y)

/-- The weighted flux pairing of a restriction. -/
theorem envFlux_restrictExt (a : Environment d lam) (V : TriadicCube d) {U : TriadicCube d}
    (p : Fin d → ℝ) (v : CubeFun (openEdges a) U) :
    envFlux a (crossingClusterVertices (openEdges a) V) p (cubeRestrictExt V v) = (1 / 2 : ℝ) *
      ∑ x ∈ crossingClusterVertices (openEdges a) V, ∑ y ∈ crossingClusterVertices (openEdges a) V,
        envFluxTerm a U p v x y := by
  rw [envFlux_eq_sum]
  refine congrArg (fun t => (1 / 2 : ℝ) * t) (Finset.sum_congr rfl fun x hx =>
    Finset.sum_congr rfl fun y hy => ?_)
  simp only [envFluxTerm]
  rw [cubeExtend_cubeRestrictExt V v hy, cubeExtend_cubeRestrictExt V v hx]

/-- The weighted flux pairings of the restrictions to resolved subcubes. -/
theorem sum_envFlux_restrictExt (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (p : Fin d → ℝ) (v : CubeFun (openEdges a) U) :
    ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
        envFlux a (crossingClusterVertices (openEdges a) V) p (cubeRestrictExt V v) =
      (1 / 2 : ℝ) * ∑ x ∈ crossingClusterVertices (openEdges a) U,
        ∑ y ∈ crossingClusterVertices (openEdges a) U,
        (if IsResolvedSubcubePair (openEdges a) n x y then envFluxTerm a U p v x y else 0) := by
  set T := U.resolvedSubcubesAt (openEdges a) n
  have hTS : T ⊆ U.subcubesAt n := Finset.filter_subset _ _
  have hsubU : ∀ V ∈ T,
      crossingClusterVertices (openEdges a) V ⊆ crossingClusterVertices (openEdges a) U :=
    fun V hV => crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hV
  have hSx : ∀ x ∈ crossingClusterVertices (openEdges a) U,
      triadicCubeAt n x ∈ U.subcubesAt n :=
    fun x hx => TriadicCube.triadicCubeAt_mem_subcubesAt n
      (U.crossingCluster_subset (openEdges a) (mem_crossingClusterVertices.1 hx))
  rw [Finset.sum_congr rfl fun V _ => envFlux_restrictExt a V p v, ← Finset.mul_sum]
  refine congrArg (fun t => (1 / 2 : ℝ) * t) ?_
  rw [sum_subcubes_crossingCluster_eq T hTS hsubU
    (fun V x => ∑ y ∈ crossingClusterVertices (openEdges a) V, envFluxTerm a U p v x y)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hT : triadicCubeAt n x ∈ T ↔ PartitionResolved (openEdges a) (triadicCubeAt n x) := by
    rw [mem_resolvedSubcubesAt]
    exact ⟨fun h => h.2, fun h => ⟨hSx x hx, h⟩⟩
  by_cases hc : PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
      x ∈ crossingClusterVertices (openEdges a) (triadicCubeAt n x)
  · have hc' : triadicCubeAt n x ∈ T ∧
        x ∈ crossingClusterVertices (openEdges a) (triadicCubeAt n x) :=
      ⟨hT.2 hc.1, hc.2⟩
    rw [if_pos hc', ← Finset.sum_filter]
    have hsub := hsubU _ hc'.1
    congr 1
    ext y
    simp only [Finset.mem_filter, IsResolvedSubcubePair]
    exact ⟨fun h => ⟨hsub h, hc.1, hc.2, h⟩, fun h => h.2.2.2⟩
  · have hc' : ¬ (triadicCubeAt n x ∈ T ∧
        x ∈ crossingClusterVertices (openEdges a) (triadicCubeAt n x)) :=
      fun h => hc ⟨hT.1 h.1, h.2⟩
    rw [if_neg hc']
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    exact fun h => hc ⟨h.1, h.2.1⟩

/-- **Subadditivity of `ν`** (AD18.tex, Lemma 4.8, (4.33), with the error term over the
exceptional pairs). -/
theorem envCubeNu_le_sum_subcubes (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (p : Fin d → ℝ) :
    ∃ v ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w v =
          envFlux a (crossingClusterVertices (openEdges a) U) p w) ∧
      envCubeNu a U p * U.latticeVolume ≤
        ∑ x ∈ U.toIntegerCube.vertices,
          (if PartitionResolved (openEdges a) (triadicCubeAt n x)
            then envCubeNu a (triadicCubeAt n x) p else 0) +
        (1 / 2 : ℝ) * ∑ x ∈ crossingClusterVertices (openEdges a) U,
          ∑ y ∈ crossingClusterVertices (openEdges a) U,
          (if IsResolvedSubcubePair (openEdges a) n x y then 0 else envFluxTerm a U p v x y) := by
  obtain ⟨v, hv, hvar, hν⟩ := exists_envCubeNu_maximizer a (U := U) p
  refine ⟨v, hv, hvar, ?_⟩
  set T := U.resolvedSubcubesAt (openEdges a) n
  have hTS : T ⊆ U.subcubesAt n := Finset.filter_subset _ _
  have hL : ∑ x ∈ U.toIntegerCube.vertices,
      (if PartitionResolved (openEdges a) (triadicCubeAt n x)
        then envCubeNu a (triadicCubeAt n x) p else 0) =
      ∑ V ∈ T, V.latticeVolume * envCubeNu a V p :=
    sum_vertices_ite_triadicCubeAt_eq hn (fun V => envCubeNu a V p)
  have hV : ∀ V ∈ T, envFlux a (crossingClusterVertices (openEdges a) V) p
        (cubeRestrictExt V v) -
      envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V v) (cubeRestrictExt V v) / 2 ≤
      V.latticeVolume * envCubeNu a V p := by
    intro V hVT
    obtain ⟨hVS, -⟩ := mem_resolvedSubcubesAt.1 hVT
    have hVU := TriadicCube.subset_of_mem_subcubesAt hn hVS
    have hmem : cubeRestrictExt V v ∈ envCubeHarmonic a V :=
      cubeRestrictExt_mem_envCubeHarmonic hVU
        (crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hVT) hv
    have h := le_envCubeNu a p hmem
    rw [div_le_iff₀ V.latticeVolume_pos] at h
    linarith
  have hFU : envFlux a (crossingClusterVertices (openEdges a) U) p v =
      ∑ V ∈ T, envFlux a (crossingClusterVertices (openEdges a) V) p (cubeRestrictExt V v) +
      (1 / 2 : ℝ) * ∑ x ∈ crossingClusterVertices (openEdges a) U,
        ∑ y ∈ crossingClusterVertices (openEdges a) U,
        (if IsResolvedSubcubePair (openEdges a) n x y then 0 else envFluxTerm a U p v x y) := by
    rw [sum_envFlux_restrictExt hd hP hn p v, envFlux_eq_sum, ← mul_add,
      ← Finset.sum_add_distrib]
    refine congrArg (fun t => (1 / 2 : ℝ) * t) (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [envFluxTerm]
    split_ifs <;> simp
  have hBU := sum_envForm_restrictExt_le (a := a) T hTS
    (fun V hV => crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn hV) v
  have hνU : envCubeNu a U p * U.latticeVolume =
      -(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) +
        envFlux a (crossingClusterVertices (openEdges a) U) p v := by
    rw [hν, div_mul_cancel₀ _ U.latticeVolume_pos.ne']
  rw [hL, hνU, hFU]
  have hsumV := Finset.sum_le_sum hV
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsumV
  linarith

end Rigidity.Conductance
