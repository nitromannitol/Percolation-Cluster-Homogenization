import PercolationClusterHomogenization.Proofs.Conductance.CubeSubadditive
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralClusterEdges

/-!
# The weighted cluster of a triadic cube as a conductance on the lattice edges

For an environment `a` with conductances in `{0} ∪ [λ, 1]`, the weighted conductance of the
cluster of a triadic cube `U` (`envCubeCond`): `a({x, x + e_k})` on the edges with both endpoints
in `C_*(U)` and `0` elsewhere. It is `0` or at least `λ` and at most `1`, with `ω := openEdges a`
it is the unit `cubeCond` weighted by `a`. Its operator `condLaplacian` is the operator of the
weighted cluster (`condLaplacian_envCubeCond`), so a function harmonic in `envCubeHarmonic` is
harmonic for the conductance at the interior vertices of `U`
(`condLaplacian_envCubeCond_eq_zero`). The Dirichlet form of a finite set is the sum over its
edges of the weighted squared increments (`envForm_eq_sum_edges`), and the form of a resolved
subcube is at most the weighted energy density of the larger cube summed over the subcube
(`envForm_le_sum_envCubeEnergy`). The constants are those of the unit file
`Dirichlet/GeneralClusterEdges.lean`: no `λ` enters, `a ≤ 1` is the only property used.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- A coefficient is `0` or at least `λ`. -/
theorem edgeConductance_eq_zero_or (a : Environment d lam) (x y : Vertex d) :
    edgeConductance a x y = 0 ∨ (lam : ℝ) ≤ edgeConductance a x y := by
  by_cases ho : (openGraph (openEdges a)).Adj x y
  · exact Or.inr (lam_le_edgeConductance a ho)
  · exact Or.inl ((edgeConductance_eq_ite_openGraph a x y).trans (if_neg ho))

/-- The conductance of a pair that is not open-adjacent is zero. -/
theorem edgeConductance_eq_zero_of_not_openAdj (a : Environment d lam) {x y : Vertex d}
    (ho : ¬ (openGraph (openEdges a)).Adj x y) : edgeConductance a x y = 0 :=
  (edgeConductance_eq_ite_openGraph a x y).trans (if_neg ho)

/-- **The Dirichlet form of a finite set on its edges.** -/
theorem envForm_eq_sum_edges (a : Environment d lam) (S : Finset (Vertex d))
    (f : Vertex d → ℝ) :
    envForm a S (fun x => f x) (fun x => f x) =
      ∑ x ∈ S, ∑ k : Fin d, (if x + unit k ∈ S then
        edgeConductance a x (x + unit k) * (f (x + unit k) - f x) ^ 2 else 0) := by
  rw [envForm_apply]
  set g : Vertex d → Vertex d → ℝ := fun x y => edgeConductance a x y * (f x - f y) ^ 2 with hg
  have h1 : ∀ x y, (f x - f y) * edgeConductance a x y * (f x - f y) =
      if (openGraph (openEdges a)).Adj x y then g x y else 0 := by
    intro x y
    by_cases ho : (openGraph (openEdges a)).Adj x y
    · rw [if_pos ho]
      simp only [hg]
      ring
    · rw [if_neg ho, edgeConductance_eq_zero_of_not_openAdj a ho]
      ring
  have e1 : ∑ x : ↥S, ∑ y : ↥S, (f x - f y) * edgeConductance a x.1 y.1 * (f x - f y) =
      ∑ x ∈ S, ∑ y ∈ S, (if (openGraph (openEdges a)).Adj x y then g x y else 0) := by
    rw [← Finset.sum_coe_sort S (fun x => ∑ y ∈ S,
      (if (openGraph (openEdges a)).Adj x y then g x y else 0))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort S (fun y => if (openGraph (openEdges a)).Adj x.1 y then g x.1 y
      else 0)]
    exact Finset.sum_congr rfl fun y _ => h1 _ _
  rw [e1, sum_sum_openAdj_eq_two_mul_sum_unit S g
    (fun x y => by simp only [hg]; rw [edgeConductance_symm]; ring),
    ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : x + unit k ∈ S
  · by_cases ho : (openGraph (openEdges a)).Adj x (x + unit k)
    · rw [if_pos ⟨h, ho⟩, if_pos h]
      simp only [hg]
      ring
    · rw [if_neg (fun h' => ho h'.2), if_pos h, edgeConductance_eq_zero_of_not_openAdj a ho]
      ring
  · rw [if_neg (fun h' => h h'.1), if_neg h]

/-- The weighted cluster conductance of a triadic cube: `a({x, x + e_k})` on the edges with both
endpoints in `C_*(U)`, `0` elsewhere. -/
noncomputable def envCubeCond (a : Environment d lam) (U : TriadicCube d) (e : Edge d) : ℝ :=
  if e.1 ∈ crossingClusterVertices (openEdges a) U ∧
      e.1 + unit e.2 ∈ crossingClusterVertices (openEdges a) U then
    edgeConductance a e.1 (e.1 + unit e.2) else 0

/-- The cube conductance is nonnegative. -/
theorem envCubeCond_nonneg (a : Environment d lam) (U : TriadicCube d) (e : Edge d) :
    0 ≤ envCubeCond a U e := by
  unfold envCubeCond
  split_ifs
  · exact (edgeConductance_mem_Icc a _ _).1
  · exact le_rfl

/-- The cube conductance is at most `1`. -/
theorem envCubeCond_le_one (a : Environment d lam) (U : TriadicCube d) (e : Edge d) :
    envCubeCond a U e ≤ 1 := by
  unfold envCubeCond
  split_ifs
  · exact (edgeConductance_mem_Icc a _ _).2
  · exact zero_le_one

/-- The cube conductance is `0` or at least `λ`. -/
theorem envCubeCond_eq_zero_or (a : Environment d lam) (U : TriadicCube d) (e : Edge d) :
    envCubeCond a U e = 0 ∨ (lam : ℝ) ≤ envCubeCond a U e := by
  unfold envCubeCond
  split_ifs
  · exact edgeConductance_eq_zero_or a _ _
  · exact Or.inl rfl

/-- The conductance of an edge with both endpoints in the cluster. -/
theorem envCubeCond_of_mem (a : Environment d lam) {U : TriadicCube d} {x : Vertex d}
    {k : Fin d} (h1 : x ∈ crossingClusterVertices (openEdges a) U)
    (h2 : x + unit k ∈ crossingClusterVertices (openEdges a) U) :
    envCubeCond a U (x, k) = edgeConductance a x (x + unit k) := by
  unfold envCubeCond
  rw [if_pos ⟨h1, h2⟩]

/-- The cube conductance vanishes if the left endpoint is not in the crossing cluster. -/
theorem envCubeCond_eq_zero_of_not_mem_left (a : Environment d lam) {U : TriadicCube d}
    {x : Vertex d} {k : Fin d} (h : x ∉ crossingClusterVertices (openEdges a) U) :
    envCubeCond a U (x, k) = 0 := by
  unfold envCubeCond
  rw [if_neg (fun h' => h h'.1)]

/-- The cube conductance vanishes if the right endpoint is not in the crossing cluster. -/
theorem envCubeCond_eq_zero_of_not_mem_right (a : Environment d lam) {U : TriadicCube d}
    {x : Vertex d} {k : Fin d} (h : x + unit k ∉ crossingClusterVertices (openEdges a) U) :
    envCubeCond a U (x, k) = 0 := by
  unfold envCubeCond
  rw [if_neg (fun h' => h h'.2)]

/-- **The operator of the weighted cluster conductance** is the operator of the weighted
cluster on the vertices of the cluster. -/
theorem condLaplacian_envCubeCond (a : Environment d lam) (U : TriadicCube d)
    (u : Vertex d → ℝ) (x : Vertex d) :
    condLaplacian (envCubeCond a U) u x =
      if x ∈ crossingClusterVertices (openEdges a) U then
        ∑ y ∈ crossingClusterVertices (openEdges a) U, edgeConductance a x y * (u x - u y)
      else 0 := by
  set S := crossingClusterVertices (openEdges a) U
  unfold condLaplacian
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    set g : Vertex d → ℝ := fun y => edgeConductance a x y * (u x - u y) with hg
    have e1 : ∑ y ∈ S, edgeConductance a x y * (u x - u y) =
        ∑ y ∈ S, (if (openGraph (openEdges a)).Adj x y then g y else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases ho : (openGraph (openEdges a)).Adj x y
      · rw [if_pos ho]
      · rw [if_neg ho, edgeConductance_eq_zero_of_not_openAdj a ho, zero_mul]
    rw [e1, sum_openAdj_eq_sum_unit S x g]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hA : envCubeCond a U (x, k) * (u x - u (x + unit k)) =
        if x + unit k ∈ S ∧ (openGraph (openEdges a)).Adj x (x + unit k) then g (x + unit k)
          else 0 := by
      by_cases h1 : x + unit k ∈ S
      · rw [envCubeCond_of_mem a hx h1]
        by_cases ho : (openGraph (openEdges a)).Adj x (x + unit k)
        · rw [if_pos ⟨h1, ho⟩]
        · rw [if_neg (fun h' => ho h'.2), edgeConductance_eq_zero_of_not_openAdj a ho, zero_mul]
      · rw [envCubeCond_eq_zero_of_not_mem_right a h1, zero_mul, if_neg (fun h' => h1 h'.1)]
    have hB : envCubeCond a U (x - unit k, k) * (u x - u (x - unit k)) =
        if x - unit k ∈ S ∧ (openGraph (openEdges a)).Adj x (x - unit k) then g (x - unit k)
          else 0 := by
      by_cases h1 : x - unit k ∈ S
      · rw [envCubeCond_of_mem a h1 (by rw [sub_add_cancel]; exact hx), sub_add_cancel,
          edgeConductance_symm]
        by_cases ho : (openGraph (openEdges a)).Adj x (x - unit k)
        · rw [if_pos ⟨h1, ho⟩]
        · rw [if_neg (fun h' => ho h'.2), edgeConductance_eq_zero_of_not_openAdj a ho, zero_mul]
      · rw [envCubeCond_eq_zero_of_not_mem_left a h1, zero_mul, if_neg (fun h' => h1 h'.1)]
    rw [hA, hB]
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [envCubeCond_eq_zero_of_not_mem_left a hx, envCubeCond_eq_zero_of_not_mem_right a
      (by rw [sub_add_cancel]; exact hx), zero_mul, zero_mul, add_zero]

/-- **Functions of `A_*(U)` are harmonic for the weighted cluster conductance.** If `u` restricted
to `C_*(U)` is in `A_*(U)`, then `u` is harmonic for `envCubeCond a U` at every vertex of `U` whose
lattice neighbours lie in `U`. -/
theorem condLaplacian_envCubeCond_eq_zero {a : Environment d lam} {U : TriadicCube d}
    {u : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x) ∈ envCubeHarmonic a U)
    {x : Vertex d} (hx : U.IsLatticeInterior x) :
    condLaplacian (envCubeCond a U) u x = 0 := by
  rw [condLaplacian_envCubeCond]
  split_ifs with hxS
  · have h := mem_envCubeHarmonic.1 hu ⟨x, hxS⟩ hx
    rw [envOperatorAt_apply] at h
    rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) U)
      (fun y => edgeConductance a x y * (u x - u y))]
    exact h
  · rfl

/-- The weighted energy density of the cluster conductance. -/
noncomputable def envCubeEnergy (a : Environment d lam) (U : TriadicCube d) (u : Vertex d → ℝ)
    (y : Vertex d) : ℝ :=
  ∑ k : Fin d, envCubeCond a U (y, k) * (u (y + unit k) - u y) ^ 2

/-- The local cube energy is nonnegative. -/
theorem envCubeEnergy_nonneg (a : Environment d lam) (U : TriadicCube d) (u : Vertex d → ℝ)
    (y : Vertex d) : 0 ≤ envCubeEnergy a U u y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (envCubeCond_nonneg a U _) (sq_nonneg _)

/-- **The weighted energy density summed over `U` is the energy of the edges inside `U`.** -/
theorem sum_envCubeEnergy_eq_innerEdgeEnergy (a : Environment d lam) (U : TriadicCube d)
    (u : Vertex d → ℝ) :
    ∑ y ∈ U.toIntegerCube.vertices, envCubeEnergy a U u y =
      innerEdgeEnergy (envCubeCond a U) U.toIntegerCube u := by
  unfold envCubeEnergy innerEdgeEnergy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rfl
  · rw [envCubeCond_eq_zero_of_not_mem_right a, zero_mul]
    intro hy
    exact h (Finset.mem_filter.1 hy).1

/-- **The weighted Dirichlet form of a resolved subcube** is at most the weighted energy density
of the larger cube summed over the subcube. -/
theorem envForm_le_sum_envCubeEnergy (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {T U : TriadicCube d}
    (hT : PartitionResolved (openEdges a) T) (hTU : T.vertices ⊆ U.vertices)
    (hscale : T.scale ≤ U.scale) (u : Vertex d → ℝ) :
    envForm a (crossingClusterVertices (openEdges a) T) (fun x => u x) (fun x => u x) ≤
      ∑ y ∈ T.toIntegerCube.vertices, envCubeEnergy a U u y := by
  rw [envForm_eq_sum_edges]
  have hsub := crossingClusterVertices_subset_of_resolved hd hP hT hTU hscale
  have hTsub : crossingClusterVertices (openEdges a) T ⊆ T.toIntegerCube.vertices :=
    Finset.filter_subset _ _
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hTsub fun y _ _ => envCubeEnergy_nonneg a U u y)
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h1 : x + unit k ∈ crossingClusterVertices (openEdges a) T
  · rw [if_pos h1, envCubeCond_of_mem a (hsub hx) (hsub h1)]
  · rw [if_neg h1]
    exact mul_nonneg (envCubeCond_nonneg a U _) (sq_nonneg _)

end Rigidity.Conductance
