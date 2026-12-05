import PercolationClusterHomogenization.Proofs.Conductance.CubeSubadditive
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuDirichlet

/-!
# The weighted cube `ν` as a Dirichlet problem with affine data

The weighted analogue of `CubeNuDirichlet.lean` of the unit-conductance library. Summation by
parts gives `⟨∇w, a∇u⟩_S = Σ_{x ∈ S} w(x) (−∇·a∇u)(x)` (`envForm_eq_sum_envOperatorAt`), so the
functions vanishing at the vertices of `C_*(U)` outside `int(U)` are orthogonal to `A_*(U)`
(AD18.tex, (4.1)), and the Dirichlet problem with arbitrary boundary values is solvable in
`A_*(U)` (`exists_envCubeHarmonic_eq_on_boundary`). The flux pairing is the weighted Dirichlet form
against the affine function `x ↦ p · x` (`envFlux_eq_envForm_cubeClusterAffine`). Consequently, on
the partition event and for a resolved cube, the maximizer of `ν(U, p)` is affine with slope `p`
at the boundary vertices of the cluster, up to a constant, and `ν(U, p) |U| = B v v / 2` is the
least half energy of a function with these boundary values (AD18.tex, Lemma 4.3, (4.9), and (4.7)).
The affine function `cubeClusterAffine` and the boundary-increment estimates of `CubeNablaAffine`
do not depend on the conductances and are reused as they are.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Summation by parts** for the weighted form. -/
theorem envForm_eq_sum (a : Environment d lam) (S : Finset (Vertex d)) (w u : FiniteClusterFun S) :
    envForm a S w u = ∑ x : ↥S, ∑ y : ↥S, w x * (edgeConductance a x.1 y.1 * (u x - u y)) := by
  rw [envForm_apply]
  set g : ↥S → ↥S → ℝ := fun x y => w x * (edgeConductance a x.1 y.1 * (u x - u y)) with hg
  have h : ∀ x y : ↥S, (w x - w y) * edgeConductance a x.1 y.1 * (u x - u y) =
      g x y + g y x := by
    intro x y
    simp only [hg, edgeConductance_symm a y.1 x.1]
    ring
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => g y x)]
  ring

/-- The weighted form as `Σ_x w(x) (−∇·a∇u)(x)`. -/
theorem envForm_eq_sum_envOperatorAt (a : Environment d lam) (S : Finset (Vertex d))
    (w u : FiniteClusterFun S) :
    envForm a S w u = ∑ x : ↥S, w x * envOperatorAt a S x u := by
  rw [envForm_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [envOperatorAt_apply, Finset.mul_sum]

/-- A function of zero weighted energy is killed by every conductance-weighted increment. -/
theorem edgeConductance_mul_sub_eq_zero_of_envForm {a : Environment d lam} {S : Finset (Vertex d)}
    {u : FiniteClusterFun S} (hu : envForm a S u u = 0) (x y : ↥S) :
    edgeConductance a x.1 y.1 * (u x - u y) = 0 := by
  rw [envForm_apply] at hu
  have hform : ∀ x y : ↥S, (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) =
      edgeConductance a x.1 y.1 * (u x - u y) ^ 2 := fun x y => by ring
  have hterm : ∀ x y : ↥S, 0 ≤ (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) :=
    fun x y => by
      rw [hform]
      exact mul_nonneg (edgeConductance_mem_Icc a x.1 y.1).1 (sq_nonneg _)
  have hsum : ∑ x : ↥S, ∑ y : ↥S, (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) = 0 := by
    linarith
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => hterm x y).1 hsum x (Finset.mem_univ x)
  have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hterm x y).1 hx y
    (Finset.mem_univ y)
  rw [hform] at hxy0
  rcases mul_eq_zero.1 hxy0 with h | h
  · rw [h, zero_mul]
  · rw [pow_eq_zero_iff (by norm_num) |>.1 h, mul_zero]

/-- A function with zero weighted energy has vanishing pairing with every function. -/
theorem envForm_eq_zero_of_self {a : Environment d lam} {S : Finset (Vertex d)}
    {h : FiniteClusterFun S} (hh : envForm a S h h = 0) (g : FiniteClusterFun S) :
    envForm a S h g = 0 := by
  rw [envForm_apply]
  have : ∀ x y : ↥S, (h x - h y) * edgeConductance a x.1 y.1 * (g x - g y) = 0 := by
    intro x y
    have e := edgeConductance_mul_sub_eq_zero_of_envForm hh x y
    calc (h x - h y) * edgeConductance a x.1 y.1 * (g x - g y)
        = edgeConductance a x.1 y.1 * (h x - h y) * (g x - g y) := by ring
      _ = 0 := by rw [e, zero_mul]
  simp only [this, Finset.sum_const_zero, mul_zero]

/-- Constant functions have zero weighted pairing with every function. -/
theorem envForm_const_left (a : Environment d lam) (S : Finset (Vertex d)) (c : ℝ)
    (g : FiniteClusterFun S) : envForm a S (fun _ => c) g = 0 := by
  rw [envForm_apply]
  simp only [sub_self, zero_mul, Finset.sum_const_zero, mul_zero]

/-- The functions on the cluster vanishing at its vertices outside `int(U)`. -/
noncomputable def envCubeZeroBoundary (a : Environment d lam) (U : TriadicCube d) :
    Submodule ℝ (CubeFun (openEdges a) U) where
  carrier := {h | ∀ x : ↥(crossingClusterVertices (openEdges a) U),
    ¬ U.IsLatticeInterior x.1 → h x = 0}
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' x _ := rfl
  smul_mem' c h hh x hx := by simp [hh x hx]

/-- **Orthogonality** of the functions vanishing on the boundary to `A_*(U)` (AD18.tex, (4.1)). -/
theorem envForm_eq_zero_of_mem_envCubeZeroBoundary {a : Environment d lam} {U : TriadicCube d}
    {h u : CubeFun (openEdges a) U} (hh : h ∈ envCubeZeroBoundary a U)
    (hu : u ∈ envCubeHarmonic a U) :
    envForm a (crossingClusterVertices (openEdges a) U) h u = 0 := by
  rw [envForm_eq_sum_envOperatorAt]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : U.IsLatticeInterior x.1
  · rw [mem_envCubeHarmonic.1 hu x hx, mul_zero]
  · rw [hh x hx, zero_mul]

/-- Functions orthogonal to all functions vanishing on the boundary are harmonic (AD18.tex,
(4.1)). -/
theorem mem_envCubeHarmonic_of_orthogonal {a : Environment d lam} {U : TriadicCube d}
    {u : CubeFun (openEdges a) U}
    (h : ∀ h ∈ envCubeZeroBoundary a U,
      envForm a (crossingClusterVertices (openEdges a) U) h u = 0) :
    u ∈ envCubeHarmonic a U := by
  rw [mem_envCubeHarmonic]
  intro x hx
  have hδ : (Pi.single x 1 : CubeFun (openEdges a) U) ∈ envCubeZeroBoundary a U := by
    intro z hz
    have hzx : z ≠ x := fun e => hz (e ▸ hx)
    simp [hzx]
  have h1 := h _ hδ
  rw [envForm_eq_sum_envOperatorAt] at h1
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz])
    (fun hx' => absurd (Finset.mem_univ x) hx')] at h1
  simpa using h1

/-- **The Dirichlet problem.** Every boundary data on the cluster extends to a function in
`A_*(U)`. -/
theorem exists_envCubeHarmonic_eq_on_boundary {a : Environment d lam} {U : TriadicCube d}
    (g : CubeFun (openEdges a) U) :
    ∃ w ∈ envCubeHarmonic a U, w - g ∈ envCubeZeroBoundary a U := by
  set C0 := envCubeZeroBoundary a U
  let B0 : LinearMap.BilinForm ℝ C0 :=
    (envForm a (crossingClusterVertices (openEdges a) U)).compl₁₂ C0.subtype C0.subtype
  let ℓ : Module.Dual ℝ C0 :=
    -((envForm a (crossingClusterVertices (openEdges a) U)).flip g).comp C0.subtype
  have hℓ : ∀ h : C0, ℓ h = -envForm a (crossingClusterVertices (openEdges a) U) h g :=
    fun h => rfl
  obtain ⟨h, hh⟩ := LinearMap.BilinForm.exists_apply_eq_of_symm B0
    (fun u w => envForm_symm a (crossingClusterVertices (openEdges a) U) (u : CubeFun _ U) w) ℓ
    (fun h hh => by
      rw [hℓ, envForm_eq_zero_of_self (h := (h : CubeFun (openEdges a) U)) (hh h) g, neg_zero])
  refine ⟨g + h, mem_envCubeHarmonic_of_orthogonal fun h' hh' => ?_, ?_⟩
  · have e := hh ⟨h', hh'⟩
    change envForm a (crossingClusterVertices (openEdges a) U) h' h =
      -envForm a (crossingClusterVertices (openEdges a) U) h' g at e
    rw [map_add]
    linarith
  · rw [add_sub_cancel_left]
    exact h.2

/-- The weighted flux pairing is the weighted Dirichlet form against the affine function
`x ↦ p · x`. -/
theorem envFlux_eq_envForm_cubeClusterAffine (a : Environment d lam) {U : TriadicCube d}
    (p : Fin d → ℝ) (w : CubeFun (openEdges a) U) :
    envFlux a (crossingClusterVertices (openEdges a) U) p w =
      envForm a (crossingClusterVertices (openEdges a) U) w
        (cubeClusterAffine (openEdges a) U p) := by
  rw [envFlux_apply, envForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e : ∑ i, p i * ((x.1 i : ℝ) - y.1 i) =
      cubeClusterAffine (openEdges a) U p x - cubeClusterAffine (openEdges a) U p y := by
    simp only [cubeClusterAffine]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

/-- **Affine boundary values** (AD18.tex, Lemma 4.3, (4.9)). On the partition event and for a
resolved cube, a function solving the first variation equation of `ν(U, p)` coincides with
`x ↦ p · x + c` at the vertices of the cluster outside `int(U)`, for some constant `c`. -/
theorem exists_affine_boundary_of_envCubeNu_variation (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ) {v : CubeFun (openEdges a) U}
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) p w) :
    ∃ c : ℝ, ∀ x : ↥(crossingClusterVertices (openEdges a) U), ¬ U.IsLatticeInterior x.1 →
      v x = ∑ i, p i * (x.1 i : ℝ) + c := by
  set A := cubeClusterAffine (openEdges a) U p
  have horth : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w (v - A) = 0 := by
    intro w hw
    rw [map_sub, hvar w hw, envFlux_eq_envForm_cubeClusterAffine, sub_self]
  obtain ⟨w, hw, hwb⟩ := exists_envCubeHarmonic_eq_on_boundary (a := a) (v - A)
  have h1 : envForm a (crossingClusterVertices (openEdges a) U) (w - (v - A)) w = 0 :=
    envForm_eq_zero_of_mem_envCubeZeroBoundary hwb hw
  have h2 : envForm a (crossingClusterVertices (openEdges a) U) w w = 0 := by
    have h3 := horth w hw
    rw [LinearMap.map_sub₂] at h1
    rw [envForm_symm a (crossingClusterVertices (openEdges a) U) (v - A) w, h3] at h1
    linarith
  by_cases hne : Nonempty ↥(crossingClusterVertices (openEdges a) U)
  · obtain ⟨z⟩ := hne
    refine ⟨w z, fun x hx => ?_⟩
    have hbx : (w - (v - A)) x = 0 := hwb x hx
    have hwx : w x = w z := by
      have hxz := envCubeExtend_eq_of_envForm_self_eq_zero hd hP hU h2
        (mem_crossingClusterVertices.1 x.2) (mem_crossingClusterVertices.1 z.2)
      rwa [cubeExtend_apply_of_mem w x.2, cubeExtend_apply_of_mem w z.2] at hxz
    simp only [Pi.sub_apply] at hbx
    have : v x = A x + w x := by linarith
    rw [this, hwx]
    rfl
  · exact ⟨0, fun x _ => absurd ⟨x⟩ hne⟩

/-- The maximizer of `ν(U, p)`: its energy is `2 |U| ν(U, p)` and it is affine at the boundary
vertices of the cluster (AD18.tex, (4.7) and Lemma 4.3). -/
theorem exists_envCubeNu_maximizer_affine (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ) :
    ∃ v ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w v =
          envFlux a (crossingClusterVertices (openEdges a) U) p w) ∧
      envCubeNu a U p =
        envForm a (crossingClusterVertices (openEdges a) U) v v / 2 / U.latticeVolume ∧
      ∃ c : ℝ, ∀ x : ↥(crossingClusterVertices (openEdges a) U), ¬ U.IsLatticeInterior x.1 →
        v x = ∑ i, p i * (x.1 i : ℝ) + c := by
  obtain ⟨v, hv, hvar, -⟩ := exists_envCubeNu_maximizer a (U := U) p
  exact ⟨v, hv, hvar, envCubeNu_eq_of_forall_envForm_eq a hv hvar,
    exists_affine_boundary_of_envCubeNu_variation hd hP hU p hvar⟩

/-- Any solution of the first variation equation of `ν(U, p)` has energy at most
`2 |U| ν(U, p)`. -/
theorem envForm_le_of_envCubeNu_variation (a : Environment d lam) {U : TriadicCube d}
    (p : Fin d → ℝ) {v : CubeFun (openEdges a) U} (hv : v ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) p w) :
    envForm a (crossingClusterVertices (openEdges a) U) v v ≤
      2 * U.latticeVolume * envCubeNu a U p := by
  have h := le_envCubeNu a p hv
  rw [← hvar v hv, div_le_iff₀ U.latticeVolume_pos] at h
  linarith

/-- **Dirichlet principle** (AD18.tex, Lemma 4.3, cell problem). `ν(U, p) |U|` is at most half
the energy of any function on the cluster equal to `x ↦ p · x` up to a function vanishing at the
boundary vertices. -/
theorem envCubeNu_le_of_affine_boundary (a : Environment d lam) {U : TriadicCube d}
    (p : Fin d → ℝ) {w : CubeFun (openEdges a) U}
    (hw : w - cubeClusterAffine (openEdges a) U p ∈ envCubeZeroBoundary a U) :
    envCubeNu a U p ≤
      envForm a (crossingClusterVertices (openEdges a) U) w w / 2 / U.latticeVolume := by
  obtain ⟨v, hv, hvar, hν⟩ := exists_envCubeNu_maximizer a (U := U) p
  rw [hν]
  have hvol := U.latticeVolume_pos
  refine div_le_div_of_nonneg_right ?_ hvol.le
  set A := cubeClusterAffine (openEdges a) U p
  have h1 : envFlux a (crossingClusterVertices (openEdges a) U) p v =
      envForm a (crossingClusterVertices (openEdges a) U) v w := by
    rw [envFlux_eq_envForm_cubeClusterAffine]
    have h0 := envForm_eq_zero_of_mem_envCubeZeroBoundary hw hv
    rw [LinearMap.map_sub₂] at h0
    rw [envForm_symm a (crossingClusterVertices (openEdges a) U) v w,
      envForm_symm a (crossingClusterVertices (openEdges a) U) v A]
    linarith
  rw [h1]
  have hpos := envForm_self_nonneg a (crossingClusterVertices (openEdges a) U) (w - v)
  rw [LinearMap.map_sub₂, map_sub, map_sub] at hpos
  rw [envForm_symm a (crossingClusterVertices (openEdges a) U) v w] at hpos ⊢
  linarith

/-- **`ν` is the energy of the cell problem** (AD18.tex, Lemma 4.3). On the partition event and
for a resolved cube, `ν(U, p)` is attained, as the least value of `B w w / (2 |U|)` over the
functions `w` on the cluster equal to `x ↦ p · x` up to a function vanishing at the boundary
vertices (the lower bound is `envCubeNu_le_of_affine_boundary`), at the maximizer minus its
additive constant. -/
theorem exists_envCubeNu_eq_of_affine_boundary (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ) :
    ∃ w : CubeFun (openEdges a) U,
      w - cubeClusterAffine (openEdges a) U p ∈ envCubeZeroBoundary a U ∧
      envCubeNu a U p =
        envForm a (crossingClusterVertices (openEdges a) U) w w / 2 / U.latticeVolume := by
  obtain ⟨v, -, -, hν, c, hc⟩ := exists_envCubeNu_maximizer_affine hd hP hU p
  refine ⟨v - fun _ => c, fun x hx => ?_, ?_⟩
  · simp only [Pi.sub_apply, cubeClusterAffine]
    rw [hc x hx]
    ring
  · rw [hν]
    congr 2
    rw [LinearMap.map_sub₂, map_sub, map_sub,
      envForm_const_left a (crossingClusterVertices (openEdges a) U) c,
      envForm_const_left a (crossingClusterVertices (openEdges a) U) c,
      envForm_symm a (crossingClusterVertices (openEdges a) U) v (fun _ => c),
      envForm_const_left a (crossingClusterVertices (openEdges a) U) c]
    ring

end Rigidity.Conductance
