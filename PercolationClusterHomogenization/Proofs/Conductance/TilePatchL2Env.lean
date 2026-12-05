import PercolationClusterHomogenization.Proofs.Conductance.TilePatchEnv

/-!
# The patch of the maximizers of `ν` is close to the affine approximations in `L²`, with
conductances

On a resolved tile the patch `envCubeTilePatch` differs from the affine approximation of the
homogenized solution by a function vanishing off the vertices of the cluster of the tile with all
lattice neighbours in the tile, so the Poincaré inequality on the cluster applies
(`sum_sq_envCubeTilePatch_sub_le_of_poincare`). The Poincaré inequality is for the unweighted
open-edge form, which is at most `λ⁻¹` times the weighted form on the edges of the cluster
(`a ≥ λ` on open edges): the constant `4` of the unit estimate
`sum_sq_cubeTilePatch_sub_le_of_poincare` becomes `4 λ⁻¹`.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The patch is close to the affine approximations in `L²` on a tile**, by the Poincaré
inequality on the cluster of the tile (`exists_cube_sum_sq_le_of_eq_zero`). -/
theorem sum_sq_envCubeTilePatch_sub_le_of_poincare (hd : 0 < d) {a : Environment d lam} {P : ℝ}
    (hP0 : 0 ≤ P)
    (hP : PartitionEvent (openEdges a)) {k : ℕ} {z₀ : Vertex d}
    (hz₀ : ∀ t, (3 : ℤ) ^ k ∣ z₀ t + (3 : ℤ) ^ k / 2) (uh : Vertex d → ℝ) {i : Vertex d}
    (hres : PartitionResolved (openEdges a) (gridTile k z₀ i))
    (hpoincare : ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices (openEdges a) (gridTile k z₀ i) ∧
        (gridTile k z₀ i).IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices (openEdges a) (gridTile k z₀ i), f x ^ 2 ≤
        P * ∑ z ∈ crossingClusterVertices (openEdges a) (gridTile k z₀ i), ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices (openEdges a) (gridTile k z₀ i) ∧
            (openGraph (openEdges a)).Adj z (z + unit j) then (f (z + unit j) - f z) ^ 2 else 0)) :
    ∑ x ∈ (cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)).vertices,
        (envCubeTilePatch a k z₀ uh x - cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) x) ^ 2 ≤
      P *
        (4 * (lam : ℝ)⁻¹ * ((3 : ℝ) ^ k) ^ d *
          ∑ j, cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j ^ 2) := by
  set T := gridTile k z₀ i
  set Tc := cornerCube (z₀ + ((3 ^ k : ℕ) : ℤ) • i) (3 ^ k)
  have hTc : T.toIntegerCube = Tc := gridTile_toIntegerCube hz₀ i
  set p : Fin d → ℝ := fun j => cubeSlope (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) j
  set ℓ := cubeAffine (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i)
  set CT := crossingClusterVertices (openEdges a) T
  set vm := (envCubeNuMax a T p).1
  set ext := cubeExtend (openEdges a) T vm
  obtain ⟨-, hν, -⟩ := envCubeNuMax_spec hd hP hres p
  set f : Vertex d → ℝ := fun x => if x ∈ CT then envCubeTilePatch a k z₀ uh x - ℓ x else 0
    with hf
  have hCTc : CT ⊆ Tc.vertices := fun x hx => by
    rw [← hTc]
    exact Finset.filter_subset _ _ hx
  have hsum : ∑ x ∈ Tc.vertices, (envCubeTilePatch a k z₀ uh x - ℓ x) ^ 2 =
      ∑ x ∈ CT, f x ^ 2 := by
    rw [← Finset.sum_subset hCTc]
    · exact Finset.sum_congr rfl fun x hx => by rw [hf]; simp only [if_pos hx]
    · intro x hx hxC
      rw [envCubeTilePatch_eq_of_not_mem a uh hx hxC, sub_self]
      ring
  have hf0 : ∀ x, ¬(x ∈ CT ∧ T.IsLatticeInterior x) → f x = 0 := by
    intro x hx
    simp only [hf]
    split_ifs with hxC
    · have hint : ¬ T.IsLatticeInterior x := fun h => hx ⟨hxC, h⟩
      rw [envCubeTilePatch_eq_of_not_isLatticeInterior hd hP uh (hCTc hxC) hres hint, sub_self]
    · rfl
  have hP6 := hpoincare f hf0
  have hval : ∀ x ∈ CT, f x = ext x - (envCubeNuMax a T p).2 -
      ∑ j, p j * ((z₀ + ((3 ^ k : ℕ) : ℤ) • i) j : ℝ) + ℓ (z₀ + ((3 ^ k : ℕ) : ℤ) • i) -
        ℓ x := by
    intro x hx
    simp only [hf, if_pos hx]
    rw [envCubeTilePatch_eq_of_mem a uh (hCTc hx) hx]
  have hW : ∑ z ∈ CT, ∑ j : Fin d,
      (if z + unit j ∈ CT ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
        (f (z + unit j) - f z) ^ 2 else 0) ≤
      2 * ∑ z ∈ CT, ∑ j : Fin d,
        (if z + unit j ∈ CT ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
          (ext (z + unit j) - ext z) ^ 2 else 0) + 2 * (CT.card * ∑ j, p j ^ 2) := by
    have hterm : ∀ z ∈ CT, ∀ j : Fin d,
        (if z + unit j ∈ CT ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
          (f (z + unit j) - f z) ^ 2 else 0) ≤
        2 * (if z + unit j ∈ CT ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
          (ext (z + unit j) - ext z) ^ 2 else 0) + 2 * p j ^ 2 := by
      intro z hz j
      split_ifs with h
      · rw [hval _ h.1, hval z hz]
        have e : ext (z + unit j) - (envCubeNuMax a T p).2 -
            ∑ j, p j * ((z₀ + ((3 ^ k : ℕ) : ℤ) • i) j : ℝ) + ℓ (z₀ + ((3 ^ k : ℕ) : ℤ) • i) -
              ℓ (z + unit j) -
            (ext z - (envCubeNuMax a T p).2 - ∑ j, p j * ((z₀ + ((3 ^ k : ℕ) : ℤ) • i) j : ℝ) +
              ℓ (z₀ + ((3 ^ k : ℕ) : ℤ) • i) - ℓ z) =
            (ext (z + unit j) - ext z) - p j := by
          have := cubeAffine_add_unit_sub_two (3 ^ k) uh (z₀ + ((3 ^ k : ℕ) : ℤ) • i) z j
          linarith
        rw [e]
        nlinarith [sq_nonneg (ext (z + unit j) - ext z + p j)]
      · positivity
    calc _ ≤ ∑ z ∈ CT, ∑ j : Fin d,
          (2 * (if z + unit j ∈ CT ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
            (ext (z + unit j) - ext z) ^ 2 else 0) + 2 * p j ^ 2) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hterm z hz j
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hvm' : (fun x : ↥CT => ext x) = vm := by
    funext x
    exact cubeExtend_apply_of_mem vm x.2
  have hcf := envForm_eq_sum_edges a CT ext
  rw [hvm'] at hcf
  have hlamW : (lam : ℝ) * ∑ z ∈ CT, ∑ j : Fin d,
      (if z + unit j ∈ CT ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
        (ext (z + unit j) - ext z) ^ 2 else 0) ≤ envForm a CT vm vm := by
    rw [hcf, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h2 : z + unit j ∈ CT
    · rw [if_pos h2]
      by_cases ho : (openGraph (openEdges a)).Adj z (z + unit j)
      · rw [if_pos ⟨h2, ho⟩]
        exact mul_le_mul_of_nonneg_right (lam_le_edgeConductance a ho) (sq_nonneg _)
      · rw [if_neg (fun h' => ho h'.2), mul_zero]
        exact mul_nonneg (edgeConductance_mem_Icc a _ _).1 (sq_nonneg _)
    · rw [if_neg h2, if_neg (fun h' => h2 h'.1), mul_zero]
  have hvmE : envForm a CT vm vm ≤ CT.card * ∑ j, p j ^ 2 := by
    have hle := envCubeNu_le_of_affine_boundary a (U := T) p
      (w := cubeClusterAffine (openEdges a) T p)
      (by rw [sub_self]; exact Submodule.zero_mem _)
    have hvol := T.latticeVolume_pos
    rw [hν, div_le_div_iff_of_pos_right hvol, div_le_div_iff_of_pos_right (by norm_num)] at hle
    exact hle.trans (envForm_affine_le a T p)
  have hCT : (CT.card : ℝ) ≤ ((3 : ℝ) ^ k) ^ d := by
    have h1 : CT.card ≤ T.toIntegerCube.vertices.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [IntegerCube.card_vertices_eq] at h1
    have h2 : ((T.toIntegerCube.size ^ d : ℕ) : ℝ) = ((3 : ℝ) ^ k) ^ d := by
      change (((3 ^ k) ^ d : ℕ) : ℝ) = ((3 : ℝ) ^ k) ^ d
      push_cast
      rfl
    have : (CT.card : ℝ) ≤ ((T.toIntegerCube.size ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hp0 : 0 ≤ ∑ j, p j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlam0 : (0 : ℝ) < lam := lam.2.1
  have hL1 : (1 : ℝ) ≤ (lam : ℝ)⁻¹ := (one_le_inv₀ hlam0).2 lam.2.2
  have hN0 : (0 : ℝ) ≤ CT.card := Nat.cast_nonneg _
  have hWle : ∑ z ∈ CT, ∑ j : Fin d,
      (if z + unit j ∈ CT ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
        (ext (z + unit j) - ext z) ^ 2 else 0) ≤ (lam : ℝ)⁻¹ * (CT.card * ∑ j, p j ^ 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hlam0, mul_comm]
    exact hlamW.trans hvmE
  have h1 : (CT.card : ℝ) * ∑ j, p j ^ 2 ≤ (lam : ℝ)⁻¹ * (CT.card * ∑ j, p j ^ 2) :=
    le_mul_of_one_le_left (mul_nonneg hN0 hp0) hL1
  have h3 : (lam : ℝ)⁻¹ * (CT.card * ∑ j, p j ^ 2) ≤
      (lam : ℝ)⁻¹ * (((3 : ℝ) ^ k) ^ d * ∑ j, p j ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCT hp0) (by positivity)
  rw [hsum]
  refine hP6.trans (mul_le_mul_of_nonneg_left ?_ hP0)
  nlinarith [hW, hWle, h1, h3]

end Rigidity.Conductance
