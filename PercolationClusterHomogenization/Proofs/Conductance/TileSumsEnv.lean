import PercolationClusterHomogenization.Proofs.Conductance.TilePatchL2Env
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralTileSums

/-!
# Lemma 6.3 of Armstrong and Dario and the sums over the tiles of a block, with conductances

Let `a` be an environment with conductances in `{0} ∪ [λ, 1]`, `□_m` a triadic cube resolved by the
partition into good cubes, with all partition cubes of its vertices of scale at most `k`. Tile a
block of `□_m` by the triadic cubes of scale `k` and let `ṽ` be the patch of the maximizers of the
weighted `ν` on the tiles along the affine approximations of the homogenized solution `u_h`
(`envCubeTilePatch`). Then the hypotheses of the lattice Lemma 6.3
(`innerEdgeEnergy_patch_dirichletSolution_div_le`) hold for the weighted cluster conductance
`envCubeCond a ⟨m, 0⟩` of `□_m`, which is nonnegative and at most `1`: the energy of `ṽ` on a tile
is at most `σ |p|² + 2 δ` with `δ = |ν(T, p) − σ|p|²/2| + |p|² |(C_*(□_m) ∩ T) \ C_*(T)| / (2 |T|)`
(`innerEdgeEnergy_envCubeTilePatch_div_le`), and `ṽ` is affine on the faces of the tiles. This
gives the energy estimate (ii) of Lemma 6.3 on the edges inside `□_m` (`envCube_lemmaSixThree`)
with the constants of the unit statement `cube_lemmaSixThree`.

The sums of the errors of the tiles satisfy `Σ_i δ_i ≤ (ε + d (3^{k₀+1} + 1)/K) K^{-d} Σ |∇u_h|²`
when `|ν(T, ξ) − σ|ξ|²/2| ≤ ε |ξ|²` on the tiles (`envCube_sum_tileError_le`, the constants of the
unit statement), and the `L²` distances of the patch to the affine approximations satisfy
`Σ_i Σ_{tile} (ṽ − ℓ_i)² ≤ 4 λ⁻¹ P_T Σ_{edges in □_m} |∇u_h|²`
(`sum_sq_envCubeTilePatch_tiles_le_of_poincare`): the factor `λ⁻¹` is that of the tile estimate
`sum_sq_envCubeTilePatch_sub_le_of_poincare`.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The error `δ` of the tile `i` in Lemma 6.3: the convergence error of `ν` on the tile and the
affine energy of the vertices of `C_*(□_m)` in the tile outside the cluster of the tile. -/
noncomputable def envCubeTileError (a : Environment d lam) (m k : ℕ) (z₀ : Vertex d) (σ : ℝ)
    (uh : Vertex d → ℝ) (i : Vertex d) : ℝ :=
  |envCubeNu a (gridTile k z₀ i) (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j) -
      σ * (∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2) / 2| +
    (∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2) *
      (((crossingClusterVertices (openEdges a) ⟨m, 0⟩).filter
        (fun x => x ∈ (gridTile k z₀ i).vertices) \
        crossingClusterVertices (openEdges a) (gridTile k z₀ i)).card : ℝ) /
        (2 * ((3 ^ k : ℕ) : ℝ) ^ d)

/-- The tile error is nonnegative. -/
theorem envCubeTileError_nonneg (a : Environment d lam) (m k : ℕ) (z₀ : Vertex d) (σ : ℝ)
    (uh : Vertex d → ℝ) (i : Vertex d) : 0 ≤ envCubeTileError a m k z₀ σ uh i := by
  unfold envCubeTileError
  have : 0 ≤ ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

/-- **The energy of the patch on a tile in the form of the lattice Lemma 6.3.** -/
theorem innerEdgeEnergy_envCubeTilePatch_div_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {m k : ℕ}
    {z₀ : Vertex d} (hz₀ : ∀ t, (3 : ℤ) ^ k ∣ z₀ t + (3 : ℤ) ^ k / 2) {σ : ℝ}
    (uh : Vertex d → ℝ) {i : Vertex d} (hres : PartitionResolved (openEdges a) (gridTile k z₀ i)) :
    innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k))
        (envCubeTilePatch a k z₀ uh) / ((3 ^ k : ℕ) : ℝ) ^ d ≤
      ∑ j, σ * cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2 +
        2 * envCubeTileError a m k z₀ σ uh i := by
  have h := innerEdgeEnergy_envCubeTilePatch_le (m := m) hd hP hz₀ uh hres
  rw [gridTile_latticeVolume] at h
  have hK : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) ^ d := by positivity
  set P2 := ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2
  set ν := envCubeNu a (gridTile k z₀ i)
    (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j)
  set X := (((crossingClusterVertices (openEdges a) ⟨m, 0⟩).filter
    (fun x => x ∈ (gridTile k z₀ i).vertices) \
    crossingClusterVertices (openEdges a) (gridTile k z₀ i)).card : ℝ)
  have hsum : ∑ j, σ * cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2 = σ * P2 := by
    rw [← Finset.mul_sum]
  rw [hsum]
  unfold envCubeTileError
  rw [div_le_iff₀ hK]
  have habs := le_abs_self (ν - σ * P2 / 2)
  have e : 2 * (P2 * X / (2 * ((3 ^ k : ℕ) : ℝ) ^ d)) * ((3 ^ k : ℕ) : ℝ) ^ d = P2 * X := by
    field_simp
  nlinarith

/-- **Armstrong and Dario, Lemma 6.3 (ii)**, in every dimension, before bounding the errors of
the tiles and the `L²` distances to the affine approximations. -/
theorem envCube_lemmaSixThree (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {m k : ℕ}
    (hk : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube (openEdges a) x).scale ≤ k)
    {σ : ℝ} (hσ : 0 < σ) (w : Vertex d → ℝ) {r : ℕ} (hr : 0 < r) {z₀ : Vertex d}
    (hz₀ : ∀ t, (3 : ℤ) ^ k ∣ z₀ t + (3 : ℤ) ^ k / 2) (M : ℕ)
    (hsub : (cornerCube z₀ ((M + 1) * 3 ^ k)).vertices ⊆
      (shrinkCube (⟨m, 0⟩ : TriadicCube d).toIntegerCube (r + 3)).vertices)
    {D : ℕ} (hT1 : ∀ t, z₀ t ≤ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner t + D)
    (hT2 : ∀ t, (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner t +
      (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size ≤ z₀ t + (M * 3 ^ k : ℕ) + D)
    {ρ : ℕ} (hρ : 0 < ρ) {γ p : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 16) (hp : 2 < p)
    (hγp : γ * (p / (p - 2)) < 1) :
    innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (patch (cubeCutoff (cornerCube z₀ (M * 3 ^ k)) ρ)
          (envCubeTilePatch a k z₀ (dirichletSolution (constCond fun _ => σ)
            (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w))
          (dirichletSolution (constCond fun _ => σ)
            (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w)) /
        (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.size : ℕ) : ℝ) ^ d ≤
      innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
          (dirichletSolution (constCond fun _ => σ)
            (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) /
          (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.size : ℕ) : ℝ) ^ d +
        (6 * ((3 ^ k : ℕ) : ℝ) ^ d * ∑ i ∈ (cornerCube 0 M).vertices,
            envCubeTileError a m k z₀ σ (dirichletSolution (constCond fun _ => σ)
              (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) i +
          3 * (max σ 1 * ((d : ℝ) * (3 * ((1 + (d : ℝ)) * 2 ^ d * ((3 ^ k : ℕ) : ℝ) ^ 3 *
            (10 * (d : ℝ) * max σ 1 / (σ * (r : ℝ) ^ 2)) + 1 / ((3 ^ k : ℕ) : ℝ)) *
              ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
                (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
                  (dirichletSolution (constCond fun _ => σ)
                    (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w (x + unit j) -
                  dirichletSolution (constCond fun _ => σ)
                    (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w x) ^ 2 else 0)))) +
          6 * max σ 1 * ((d : ℝ) * (1 / (ρ : ℝ)) ^ 2) *
            (∑ i ∈ (cornerCube 0 M).vertices,
                ∑ x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices,
                (envCubeTilePatch a k z₀ (dirichletSolution (constCond fun _ => σ)
                    (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w) x -
                  cubeAffine (3 ^ k) (dirichletSolution (constCond fun _ => σ)
                    (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w)
                    (z₀ + ((3 ^ k : ℕ) : ℤ) • i) x) ^ 2 +
              ∑ i ∈ (cornerCube 0 M).vertices,
                ∑ x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices,
                (dirichletSolution (constCond fun _ => σ)
                    (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w x -
                  cubeAffine (3 ^ k) (dirichletSolution (constCond fun _ => σ)
                    (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) w)
                    (z₀ + ((3 ^ k : ℕ) : ℤ) • i) x) ^ 2)) /
          (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.size : ℕ) : ℝ) ^ d +
        (2 + 3 * max σ 1 / σ) *
          (2 * ((∑ x ∈ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (D + ρ + 3 ^ k + 1),
              ∑ j : Fin d, (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
                σ * (w (x + unit j) - w x) ^ 2 else 0)) /
                (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.size : ℕ) : ℝ) ^ d) +
            88 * max σ 1 * Real.exp (γ + 4 * γ ^ 2) *
              ((2 * (d : ℝ)) ^ (p / (p - 2)) / (1 - γ * (p / (p - 2)))) ^ (1 - 2 / p) *
              ((((D + ρ + 3 ^ k : ℕ) : ℝ) + 1) /
                (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size) ^ γ *
              ((∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, √(∑ j : Fin d,
                  (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
                    (w (x + unit j) - w x) ^ 2 else 0)) ^ p) /
                (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.size : ℕ) : ℝ) ^ d) ^ (2 / p)) := by
  set Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  set uh := dirichletSolution (constCond fun _ => σ) (cubeInterior Q) w
  have hL : 0 < Q.size := by change 0 < 3 ^ m; positivity
  have hK : 0 < 3 ^ k := by positivity
  have hres : ∀ i ∈ (cornerCube 0 (M + 1)).vertices,
      PartitionResolved (openEdges a) (gridTile k z₀ i) :=
    fun i hi y hy => hk y (gridTile_vertices_subset_of_block hz₀ hsub hi hy)
  have hsub' : (cornerCube z₀ ((M + 1) * 3 ^ k)).vertices ⊆ (shrinkCube Q (r + 3)).vertices :=
    hsub
  refine innerEdgeEnergy_patch_dirichletSolution_div_le (d := d) hd (fun _ => σ)
    (lam := σ) (Λ := max σ 1) hσ (fun _ => ⟨le_rfl, le_max_left _ _⟩) (envCubeCond a ⟨m, 0⟩)
    (fun e => envCubeCond_nonneg a _ e)
    (fun e => (envCubeCond_le_one a _ e).trans (le_max_right _ _))
    Q hL w hr z₀ M hK hsub' hT1 hT2 hρ (envCubeTilePatch a k z₀ uh) (envCubeTileError a m k z₀ σ uh)
    (fun i => envCubeTileError_nonneg a m k z₀ σ uh i) (fun i hi => ?_) (fun i hi j x hx _ => ?_)
    hγ0 hγ hp hγp
  · exact innerEdgeEnergy_envCubeTilePatch_div_le hd hP hz₀ uh (hres i (mem_cornerCube_succ hi))
  · have hi1 := mem_cornerCube_succ hi
    have hxT : x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices :=
      ((IntegerCube.mem_upperFace _ j x).1 hx).1
    have hnext : i + unit j ∈ (cornerCube 0 (M + 1)).vertices := by
      rw [IntegerCube.mem_vertices] at hi ⊢
      intro t
      have h := hi t
      simp only [cornerCube, Pi.zero_apply, zero_add, Pi.add_apply, unit, Pi.single_apply] at h ⊢
      split_ifs <;> constructor <;> push_cast <;> omega
    refine ⟨envCubeTilePatch_eq_of_not_isLatticeInterior hd hP uh hxT (hres i hi1)
      (not_isLatticeInterior_of_mem_upperFace hz₀ hx), ?_⟩
    have h2 := envCubeTilePatch_eq_of_not_isLatticeInterior hd hP uh (add_unit_mem_next_tile hx)
      (hres _ hnext) (not_isLatticeInterior_next_tile hz₀ hx)
    rw [h2, smul_add, add_assoc]

/-- **The errors of the tiles.** -/
theorem envCube_sum_tileError_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {m k k₀ : ℕ}
    (hk₀k : k₀ ≤ k) (hU : PartitionResolved (openEdges a) ⟨m, 0⟩)
    (hk₀ : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube (openEdges a) x).scale ≤ k₀)
    {σ ε : ℝ} (hε0 : 0 ≤ ε)
    (hconv : ∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
      ∀ ξ : Fin d → ℝ, |envCubeNu a T ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤ ε * ∑ j, ξ j ^ 2)
    {z₀ : Vertex d} (hz₀ : ∀ t, (3 : ℤ) ^ k ∣ z₀ t + (3 : ℤ) ^ k / 2) (uh : Vertex d → ℝ)
    {M r : ℕ}
    (hsub : (cornerCube z₀ ((M + 1) * 3 ^ k)).vertices ⊆
      (shrinkCube (⟨m, 0⟩ : TriadicCube d).toIntegerCube (r + 3)).vertices) :
    ∑ i ∈ (cornerCube 0 M).vertices, envCubeTileError a m k z₀ σ uh i ≤
      (ε + d * (3 ^ (k₀ + 1) + 1) / ((3 ^ k : ℕ) : ℝ)) *
        ((∑ y ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
          (if y + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
            (uh (y + unit j) - uh y) ^ 2 else 0)) / ((3 ^ k : ℕ) : ℝ) ^ d) := by
  set Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  have hK : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
  have hpt : ∀ i ∈ (cornerCube 0 M).vertices, envCubeTileError a m k z₀ σ uh i ≤
      (ε + d * (3 ^ (k₀ + 1) + 1) / ((3 ^ k : ℕ) : ℝ)) *
        ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2 := by
    intro i hi
    have hTU := gridTile_vertices_subset_of_block hz₀ hsub (mem_cornerCube_succ hi)
    have hTres : PartitionResolved (openEdges a) (gridTile k z₀ i) := fun y hy =>
      (hk₀ y (hTU hy)).trans hk₀k
    have hX := card_sdiff_crossingClusterVertices_le (T := gridTile k z₀ i) hd hP hU hTres hk₀
    have hν := hconv _ rfl hTU (fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j)
    unfold envCubeTileError
    set P2 := ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2
    have hP2 : 0 ≤ P2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set X := (((crossingClusterVertices (openEdges a) ⟨m, 0⟩).filter
      (fun x => x ∈ (gridTile k z₀ i).vertices) \
      crossingClusterVertices (openEdges a) (gridTile k z₀ i)).card : ℝ)
    have hscale : (gridTile k z₀ i).scale = k := rfl
    rw [hscale] at hX
    have hKd : ((3 ^ k : ℕ) : ℝ) ^ d = ((3 ^ k : ℕ) : ℝ) ^ (d - 1) * ((3 ^ k : ℕ) : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have h2 : P2 * X / (2 * ((3 ^ k : ℕ) : ℝ) ^ d) ≤
        d * (3 ^ (k₀ + 1) + 1) / ((3 ^ k : ℕ) : ℝ) * P2 := by
      rw [div_le_iff₀ (by positivity)]
      have : P2 * X ≤ P2 * (2 * d * ((3 ^ (k₀ + 1) + 1 : ℕ) : ℝ) * ((3 ^ k : ℕ) : ℝ) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hX hP2
      have e : d * (3 ^ (k₀ + 1) + 1) / ((3 ^ k : ℕ) : ℝ) * P2 * (2 * ((3 ^ k : ℕ) : ℝ) ^ d) =
          P2 * (2 * d * ((3 ^ (k₀ + 1) + 1 : ℕ) : ℝ) * ((3 ^ k : ℕ) : ℝ) ^ (d - 1)) := by
        rw [hKd]
        push_cast
        field_simp
      linarith
    linarith
  have hslope := sum_sq_cubeSlope_tiles_le Q uh (z := z₀) (M := M) (N := 3 ^ k) (by positivity)
    (fun x hx => shrinkCube_vertices_mono Q (show 1 ≤ r + 3 by omega)
      (hsub (cornerCube_mul_subset_succ z₀ M (3 ^ k) hx)))
  calc _ ≤ ∑ i ∈ (cornerCube 0 M).vertices, (ε + d * (3 ^ (k₀ + 1) + 1) / ((3 ^ k : ℕ) : ℝ)) *
        ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2 := Finset.sum_le_sum hpt
    _ = _ := by rw [← Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact_mod_cast hslope
        · positivity

/-- **The `L²` distances of the patch to the affine approximations on the tiles.** -/
theorem sum_sq_envCubeTilePatch_tiles_le_of_poincare (hd : 0 < d) {a : Environment d lam}
    {P : ℝ} (hP0 : 0 ≤ P)
    (hP : PartitionEvent (openEdges a)) {m k k₀ : ℕ} (hk₀k : k₀ ≤ k)
    (hk₀ : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube (openEdges a) x).scale ≤ k₀)
    (hpoincare : ∀ T : TriadicCube d, T.scale = k →
      T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
      ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices (openEdges a) T ∧ T.IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices (openEdges a) T, f x ^ 2 ≤
        P * ∑ z ∈ crossingClusterVertices (openEdges a) T, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices (openEdges a) T ∧
            (openGraph (openEdges a)).Adj z (z + unit j) then
            (f (z + unit j) - f z) ^ 2 else 0))
    {z₀ : Vertex d} (hz₀ : ∀ t, (3 : ℤ) ^ k ∣ z₀ t + (3 : ℤ) ^ k / 2) (uh : Vertex d → ℝ)
    {M r : ℕ}
    (hsub : (cornerCube z₀ ((M + 1) * 3 ^ k)).vertices ⊆
      (shrinkCube (⟨m, 0⟩ : TriadicCube d).toIntegerCube (r + 3)).vertices) :
    ∑ i ∈ (cornerCube 0 M).vertices,
        ∑ x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices,
          (envCubeTilePatch a k z₀ uh x -
            cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) x) ^ 2 ≤
      P *
        (4 * (lam : ℝ)⁻¹ * ∑ y ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
          (if y + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
            (uh (y + unit j) - uh y) ^ 2 else 0)) := by
  set Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  have hpt : ∀ i ∈ (cornerCube 0 M).vertices,
      ∑ x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices,
        (envCubeTilePatch a k z₀ uh x - cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) x) ^ 2 ≤
      P * (4 * (lam : ℝ)⁻¹ * ((3 : ℝ) ^ k) ^ d *
        ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2) := by
    intro i hi
    have hTU := gridTile_vertices_subset_of_block hz₀ hsub (mem_cornerCube_succ hi)
    exact sum_sq_envCubeTilePatch_sub_le_of_poincare hd hP0 hP hz₀ uh
      (fun x hx => (hk₀ x (hTU hx)).trans hk₀k)
      (hpoincare _ rfl hTU)
  have hslope := sum_sq_cubeSlope_tiles_le Q uh (z := z₀) (M := M) (N := 3 ^ k) (by positivity)
    (fun x hx => shrinkCube_vertices_mono Q (show 1 ≤ r + 3 by omega)
      (hsub (cornerCube_mul_subset_succ z₀ M (3 ^ k) hx)))
  have hKd : ((3 ^ k : ℕ) : ℝ) ^ d = ((3 : ℝ) ^ k) ^ d := by push_cast; rfl
  rw [hKd] at hslope
  calc _ ≤ ∑ i ∈ (cornerCube 0 M).vertices,
        P * (4 * (lam : ℝ)⁻¹ * ((3 : ℝ) ^ k) ^ d *
          ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2) :=
        Finset.sum_le_sum hpt
    _ = P * (4 * (lam : ℝ)⁻¹ * ((3 : ℝ) ^ k) ^ d * ∑ i ∈ (cornerCube 0 M).vertices,
          ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ P * (4 * (lam : ℝ)⁻¹ * ((3 : ℝ) ^ k) ^ d * ((∑ y ∈ Q.vertices, ∑ j : Fin d,
          (if y + unit j ∈ Q.vertices then (uh (y + unit j) - uh y) ^ 2 else 0)) /
            ((3 : ℝ) ^ k) ^ d)) := by
        have hL0 : (0 : ℝ) ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hP0
        exact_mod_cast hslope
    _ = _ := by
        congr 1
        field_simp

end Rigidity.Conductance
