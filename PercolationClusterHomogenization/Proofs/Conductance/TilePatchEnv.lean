import PercolationClusterHomogenization.Proofs.Conductance.LemmaSixTwoEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuDirichlet
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralTilePatch

/-!
# The maximizers of `ν` on the tiles of `ℤᵈ`, patched along the affine approximations, with
conductances

Fix a point `z₀` of the triadic grid of scale `k`, `K = 3^k`, an environment `a` with conductances
in `{0} ∪ [λ, 1]` and a function `u_h` (the homogenized solution). On the tile `i` the patch
`envCubeTilePatch` is the maximizer of the weighted `ν(T, p_i)` (`envCubeNuMax`, from
`exists_envCubeNu_maximizer_affine`) shifted to equal the affine approximation `ℓ_i` of `u_h` at
the vertices of the cluster of the tile with a lattice neighbour outside it, and `ℓ_i` elsewhere,
as in the proof of Lemma 6.3 of the source. Then

* the patch is `ℓ_i` at the vertices of the tile with a lattice neighbour outside it
  (`envCubeTilePatch_eq_of_not_isLatticeInterior`);
* the energy of the patch on the edges of `C_*(□_m)` inside a resolved tile, for the weighted
  conductance `envCubeCond a ⟨m, 0⟩`, is at most `2 |T| ν(T, p_i) + |p_i|² |(C_*(□_m) ∩ T) \
  C_*(T)|` (`innerEdgeEnergy_envCubeTilePatch_le`); the constants are those of the unit file, since
  only `a ≤ 1` is used;
* the weighted energy of an affine function on a cluster is at most `|C_*(T)| |p|²`
  (`envForm_affine_le`); the `L²` estimate is in `TilePatchL2Env`.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The cube conductance is at most the edge conductance. -/
theorem envCubeCond_le_edgeConductance (a : Environment d lam) (U : TriadicCube d) (x : Vertex d)
    (k : Fin d) : envCubeCond a U (x, k) ≤ edgeConductance a x (x + unit k) := by
  unfold envCubeCond
  split_ifs
  · exact le_rfl
  · exact (edgeConductance_mem_Icc a _ _).1

/-- The cube conductance vanishes on an edge that is not open. -/
theorem envCubeCond_eq_zero_of_not_openAdj (a : Environment d lam) (U : TriadicCube d)
    {x : Vertex d} {k : Fin d} (h : ¬ (openGraph (openEdges a)).Adj x (x + unit k)) :
    envCubeCond a U (x, k) = 0 :=
  le_antisymm ((envCubeCond_le_edgeConductance a U x k).trans
    (edgeConductance_eq_zero_of_not_openAdj a h).le) (envCubeCond_nonneg a U _)

/-- The maximizer of `ν(T, p)`, with the constant of its affine boundary values, on the partition
event for a resolved cube (and `0` otherwise). -/
noncomputable def envCubeNuMax (a : Environment d lam) (T : TriadicCube d) (p : Fin d → ℝ) :
    CubeFun (openEdges a) T × ℝ :=
  if h : 0 < d ∧ PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) T then
    (Classical.choose (exists_envCubeNu_maximizer_affine h.1 h.2.1 h.2.2 p),
      Classical.choose
        (Classical.choose_spec (exists_envCubeNu_maximizer_affine h.1 h.2.1 h.2.2 p)).2.2.2)
  else (0, 0)

/-- Specification of the maximiser `envCubeNuMax` of the energy functional. -/
theorem envCubeNuMax_spec (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {T : TriadicCube d}
    (hT : PartitionResolved (openEdges a) T) (p : Fin d → ℝ) :
    (envCubeNuMax a T p).1 ∈ envCubeHarmonic a T ∧
      envCubeNu a T p =
        envForm a (crossingClusterVertices (openEdges a) T) (envCubeNuMax a T p).1
          (envCubeNuMax a T p).1 / 2 / T.latticeVolume ∧
      ∀ x : ↥(crossingClusterVertices (openEdges a) T), ¬ T.IsLatticeInterior x.1 →
        (envCubeNuMax a T p).1 x = ∑ i, p i * (x.1 i : ℝ) + (envCubeNuMax a T p).2 := by
  have h : 0 < d ∧ PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) T := ⟨hd, hP, hT⟩
  unfold envCubeNuMax
  rw [dif_pos h]
  obtain ⟨hv, -, hν, hc⟩ :=
    Classical.choose_spec (exists_envCubeNu_maximizer_affine h.1 h.2.1 h.2.2 p)
  exact ⟨hv, hν, Classical.choose_spec hc⟩

/-- The patch of the maximizers of `ν` on the tiles along the affine approximations of `uh`. -/
noncomputable def envCubeTilePatch (a : Environment d lam) (k : ℕ) (z₀ : Vertex d)
    (uh : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  if hx : x ∈ crossingClusterVertices (openEdges a) (gridTile k z₀ (tileIdx (3 ^ k) z₀ x)) then
    (envCubeNuMax a (gridTile k z₀ (tileIdx (3 ^ k) z₀ x))
        (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x) j)).1
        ⟨x, hx⟩ -
      (envCubeNuMax a (gridTile k z₀ (tileIdx (3 ^ k) z₀ x))
        (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x) j)).2 -
      ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x) j *
        ((z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x) j : ℝ) +
      cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x)
        (z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x)
  else cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x) x

/-- **The patch is the affine approximation at the vertices of a tile with a lattice neighbour
outside it.** -/
theorem envCubeTilePatch_eq_of_not_isLatticeInterior (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {k : ℕ}
    {z₀ : Vertex d} (uh : Vertex d → ℝ) {i x : Vertex d}
    (hx : x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices)
    (hres : PartitionResolved (openEdges a) (gridTile k z₀ i))
    (hint : ¬ (gridTile k z₀ i).IsLatticeInterior x) :
    envCubeTilePatch a k z₀ uh x = cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) x := by
  have hidx : tileIdx (3 ^ k) z₀ x = i := tileIdx_eq_of_mem (by positivity) z₀ hx
  subst hidx
  unfold envCubeTilePatch
  split_ifs with hxC
  · obtain ⟨-, -, hbd⟩ := envCubeNuMax_spec hd hP hres
      (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • tileIdx (3 ^ k) z₀ x) j)
    rw [hbd ⟨x, hxC⟩ hint, cubeAffine_eq_add (3 ^ k) uh _ x]
    simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  · rfl

/-- On the cluster of its tile, the patch is the maximizer up to a constant. -/
theorem envCubeTilePatch_eq_of_mem (a : Environment d lam) {k : ℕ} {z₀ : Vertex d}
    (uh : Vertex d → ℝ) {i x : Vertex d}
    (hx : x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices)
    (hxC : x ∈ crossingClusterVertices (openEdges a) (gridTile k z₀ i)) :
    envCubeTilePatch a k z₀ uh x =
      cubeExtend (openEdges a) (gridTile k z₀ i)
          (envCubeNuMax a (gridTile k z₀ i) (fun j => cubeSlope (3 ^ k) uh
            (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j)).1 x -
        (envCubeNuMax a (gridTile k z₀ i)
          (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j)).2 -
        ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j *
          ((z₀ + ((3 ^ k : ℕ) : ℤ) • i) j : ℝ) +
        cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (z₀ + ((3 ^ k : ℕ) : ℤ) • i) := by
  have hidx : tileIdx (3 ^ k) z₀ x = i := tileIdx_eq_of_mem (by positivity) z₀ hx
  subst hidx
  unfold envCubeTilePatch
  rw [dif_pos hxC, cubeExtend_apply_of_mem _ hxC]

/-- Off the cluster of its tile, the patch is the affine approximation. -/
theorem envCubeTilePatch_eq_of_not_mem (a : Environment d lam) {k : ℕ} {z₀ : Vertex d}
    (uh : Vertex d → ℝ) {i x : Vertex d}
    (hx : x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices)
    (hxC : x ∉ crossingClusterVertices (openEdges a) (gridTile k z₀ i)) :
    envCubeTilePatch a k z₀ uh x = cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) x := by
  have hidx : tileIdx (3 ^ k) z₀ x = i := tileIdx_eq_of_mem (by positivity) z₀ hx
  subst hidx
  unfold envCubeTilePatch
  rw [dif_neg hxC]

/-- **The energy of the patch on a resolved tile.** -/
theorem innerEdgeEnergy_envCubeTilePatch_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {m k : ℕ}
    {z₀ : Vertex d} (hz₀ : ∀ t, (3 : ℤ) ^ k ∣ z₀ t + (3 : ℤ) ^ k / 2)
    (uh : Vertex d → ℝ) {i : Vertex d} (hres : PartitionResolved (openEdges a) (gridTile k z₀ i)) :
    innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k))
        (envCubeTilePatch a k z₀ uh) ≤
      2 * (gridTile k z₀ i).latticeVolume * envCubeNu a (gridTile k z₀ i)
          (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j) +
        (∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2) *
          (((crossingClusterVertices (openEdges a) ⟨m, 0⟩).filter
              (fun x => x ∈ (gridTile k z₀ i).vertices) \
            crossingClusterVertices (openEdges a) (gridTile k z₀ i)).card : ℝ) := by
  set T := gridTile k z₀ i
  set Tc := cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)
  have hTc : T.toIntegerCube = Tc := gridTile_toIntegerCube hz₀ i
  have hmemT : ∀ y, y ∈ Tc.vertices ↔ y ∈ T.vertices := fun y => by
    rw [← hTc, TriadicCube.mem_toIntegerCube_vertices]
  set p : Fin d → ℝ := fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j
  set vm := (envCubeNuMax a T p).1
  set ext := cubeExtend (openEdges a) T vm
  set CT := crossingClusterVertices (openEdges a) T
  set CU := crossingClusterVertices (openEdges a) ⟨m, 0⟩
  set X := (CU.filter fun x => x ∈ T.vertices) \ CT
  set v := envCubeTilePatch a k z₀ uh
  obtain ⟨-, hν, -⟩ := envCubeNuMax_spec hd hP hres p
  have hE : innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) Tc v =
      ∑ x ∈ Tc.vertices, ∑ j : Fin d, (if x + unit j ∈ Tc.vertices then
        envCubeCond a ⟨m, 0⟩ (x, j) * (v (x + unit j) - v x) ^ 2 else 0) := by
    unfold innerEdgeEnergy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
  rw [hE]
  have hterm : ∀ x ∈ Tc.vertices, ∑ j : Fin d, (if x + unit j ∈ Tc.vertices then
      envCubeCond a ⟨m, 0⟩ (x, j) * (v (x + unit j) - v x) ^ 2 else 0) ≤
      (if x ∈ CT then ∑ j : Fin d, (if x + unit j ∈ CT then
        edgeConductance a x (x + unit j) * (ext (x + unit j) - ext x) ^ 2 else 0) else 0) +
      (if x ∈ X then ∑ j, p j ^ 2 else 0) := by
    intro x hx
    by_cases hxC : x ∈ CT
    · rw [if_pos hxC, if_neg (fun h => (Finset.mem_sdiff.1 h).2 hxC), add_zero]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h1 : x + unit j ∈ Tc.vertices
      · rw [if_pos h1]
        by_cases h2 : x + unit j ∈ CT
        · rw [if_pos h2,
            show v (x + unit j) = _ from envCubeTilePatch_eq_of_mem a uh h1 h2,
            show v x = _ from envCubeTilePatch_eq_of_mem a uh hx hxC]
          have e : ∀ a b c d : ℝ, (a - c - d + b) - (ext x - c - d + b) = a - ext x := by
            intros; ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (envCubeCond_le_edgeConductance a _ x j)
            (sq_nonneg _)
        · rw [if_neg h2]
          have hc : envCubeCond a ⟨m, 0⟩ (x, j) = 0 := by
            refine envCubeCond_eq_zero_of_not_openAdj a _ fun hadj => h2 ?_
            exact mem_crossingClusterVertices_of_adj hxC ((hmemT _).1 h1) hadj
          rw [hc, zero_mul]
      · rw [if_neg h1]
        split_ifs
        · exact mul_nonneg (edgeConductance_mem_Icc a _ _).1 (sq_nonneg _)
        · exact le_rfl
    · rw [if_neg hxC, zero_add]
      by_cases hxX : x ∈ X
      · rw [if_pos hxX]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h1 : x + unit j ∈ Tc.vertices
        · rw [if_pos h1]
          by_cases hc0 : envCubeCond a ⟨m, 0⟩ (x, j) = 0
          · rw [hc0, zero_mul]
            exact sq_nonneg _
          · have hadj : (openGraph (openEdges a)).Adj x (x + unit j) :=
              by_contra fun h => hc0 (envCubeCond_eq_zero_of_not_openAdj a _ h)
            have hyC : x + unit j ∉ CT := fun hy =>
              hxC (mem_crossingClusterVertices_of_adj hy ((hmemT _).1 hx) hadj.symm)
            rw [show v (x + unit j) = _ from envCubeTilePatch_eq_of_not_mem a uh h1 hyC,
              show v x = _ from envCubeTilePatch_eq_of_not_mem a uh hx hxC,
              cubeAffine_add_unit_sub_two]
            calc envCubeCond a ⟨m, 0⟩ (x, j) * p j ^ 2 ≤ 1 * p j ^ 2 :=
                  mul_le_mul_of_nonneg_right (envCubeCond_le_one a _ _) (sq_nonneg _)
              _ = p j ^ 2 := one_mul _
        · rw [if_neg h1]
          exact sq_nonneg _
      · rw [if_neg hxX]
        refine Finset.sum_nonpos fun j _ => ?_
        split_ifs with h1
        · have hxU : x ∉ CU := fun hxU =>
            hxX (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hxU, (hmemT x).1 hx⟩, hxC⟩)
          rw [envCubeCond_eq_zero_of_not_mem_left a hxU, zero_mul]
        · exact le_rfl
  have hCTc : CT ⊆ Tc.vertices := fun x hx => by
    rw [← hTc]
    exact Finset.filter_subset _ _ hx
  have hXc : X ⊆ Tc.vertices := fun x hx => by
    rw [hmemT]
    exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
  have hvm' : (fun x : ↥CT => ext x) = vm := by
    funext x
    exact cubeExtend_apply_of_mem vm x.2
  have hcf := envForm_eq_sum_edges a CT ext
  rw [hvm'] at hcf
  have hvol := T.latticeVolume_pos
  calc _ ≤ ∑ x ∈ Tc.vertices, ((if x ∈ CT then ∑ j : Fin d, (if x + unit j ∈ CT then
          edgeConductance a x (x + unit j) * (ext (x + unit j) - ext x) ^ 2 else 0) else 0) +
        (if x ∈ X then ∑ j, p j ^ 2 else 0)) := Finset.sum_le_sum hterm
    _ = ∑ x ∈ CT, ∑ j : Fin d, (if x + unit j ∈ CT then
          edgeConductance a x (x + unit j) * (ext (x + unit j) - ext x) ^ 2 else 0) +
        (∑ j, p j ^ 2) * X.card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr hCTc, Finset.inter_eq_right.mpr hXc, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
    _ = 2 * T.latticeVolume * envCubeNu a T p + (∑ j, p j ^ 2) * X.card := by
        rw [← hcf, hν]
        field_simp
        rfl

/-- The weighted energy of an affine function on the edges of a cluster. -/
theorem envForm_affine_le (a : Environment d lam) (T : TriadicCube d) (p : Fin d → ℝ) :
    envForm a (crossingClusterVertices (openEdges a) T) (cubeClusterAffine (openEdges a) T p)
      (cubeClusterAffine (openEdges a) T p) ≤
      (crossingClusterVertices (openEdges a) T).card * ∑ j, p j ^ 2 := by
  have hcf := envForm_eq_sum_edges a (crossingClusterVertices (openEdges a) T)
    (fun x => ∑ i, p i * (x i : ℝ))
  have e : (fun x : ↥(crossingClusterVertices (openEdges a) T) =>
      (fun x : Vertex d => ∑ i, p i * (x i : ℝ)) x) = cubeClusterAffine (openEdges a) T p := rfl
  rw [e] at hcf
  rw [hcf, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · have h : ∑ i, p i * ((x + unit j) i : ℝ) - ∑ i, p i * (x i : ℝ) = p j := by
      rw [← Finset.sum_sub_distrib]
      simp only [Pi.add_apply, unit, Pi.single_apply, Int.cast_add, mul_add, add_sub_cancel_left]
      simp
    rw [h]
    calc edgeConductance a x (x + unit j) * p j ^ 2 ≤ 1 * p j ^ 2 :=
          mul_le_mul_of_nonneg_right (edgeConductance_mem_Icc a _ _).2 (sq_nonneg _)
      _ = p j ^ 2 := one_mul _
  · exact sq_nonneg _

end Rigidity.Conductance
