import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeEnergy

/-!
# Variations on a finite cluster of a cube

The Dirichlet form and harmonic spaces are defined on a finite set of
vertices, with harmonicity imposed on a specified set of test vertices.
On a crossing cluster these recover the original cube form and harmonic space.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {S : Finset (Vertex d)}

/-- Functions on the specified finite set of vertices. -/
abbrev FiniteClusterFun (S : Finset (Vertex d)) : Type := ↥S → ℝ

/-- Evaluation on a finite set extended by zero. -/
noncomputable def finiteClusterEval (S : Finset (Vertex d)) (x : Vertex d) :
    Module.Dual ℝ (FiniteClusterFun S) :=
  if h : x ∈ S then LinearMap.proj (R := ℝ) (φ := fun _ : ↥S => ℝ) ⟨x, h⟩ else 0

theorem finiteClusterEval_apply_of_mem {S : Finset (Vertex d)} (u : FiniteClusterFun S)
    {x : Vertex d} (hx : x ∈ S) : finiteClusterEval S x u = u ⟨x, hx⟩ := by
  simp [finiteClusterEval, hx]

private def finiteClusterProj (x : ↥S) : Module.Dual ℝ (FiniteClusterFun S) :=
  LinearMap.proj (R := ℝ) (φ := fun _ : ↥S => ℝ) x

/-- The Dirichlet form on open edges of the finite set, with each undirected
edge counted once. -/
noncomputable def finiteClusterForm (ω : Configuration d) (S : Finset (Vertex d)) :
    LinearMap.BilinForm ℝ (FiniteClusterFun S) := by
  classical
  exact (1 / 2 : ℝ) • ∑ x : ↥S, ∑ y : ↥S,
    if (openGraph ω).Adj x.1 y.1 then
      (LinearMap.mul ℝ ℝ).compl₁₂ (finiteClusterProj x - finiteClusterProj y)
        (finiteClusterProj x - finiteClusterProj y)
    else 0

theorem finiteClusterForm_apply (u v : FiniteClusterFun S) :
    finiteClusterForm ω S u v =
      (1 / 2 : ℝ) * ∑ x : ↥S, ∑ y : ↥S,
        if (openGraph ω).Adj x.1 y.1 then (u x - u y) * (v x - v y) else 0 := by
  classical
  simp only [finiteClusterForm, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [LinearMap.compl₁₂_apply, finiteClusterProj, sub_mul]

theorem finiteClusterForm_symm (u v : FiniteClusterFun S) :
    finiteClusterForm ω S u v = finiteClusterForm ω S v u := by
  classical
  rw [finiteClusterForm_apply, finiteClusterForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact mul_comm _ _
  · rfl

theorem finiteClusterForm_self_nonneg (u : FiniteClusterFun S) :
    0 ≤ finiteClusterForm ω S u u := by
  classical
  rw [finiteClusterForm_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

/-- A function of zero energy is constant across every open edge in the
finite set. -/
theorem eq_of_finiteClusterForm_self_eq_zero {u : FiniteClusterFun S}
    (hzero : finiteClusterForm ω S u u = 0) {x y : ↥S} (hxy : (openGraph ω).Adj x.1 y.1) :
    u x = u y := by
  classical
  let e (a b : ↥S) : ℝ :=
    if (openGraph ω).Adj a.1 b.1 then (u a - u b) * (u a - u b) else 0
  have he (a b : ↥S) : 0 ≤ e a b := by
    dsimp only [e]
    split_ifs
    · exact mul_self_nonneg _
    · exact le_rfl
  rw [finiteClusterForm_apply] at hzero
  change (1 / 2 : ℝ) * ∑ a : ↥S, ∑ b : ↥S, e a b = 0 at hzero
  have hsum : ∑ a : ↥S, ∑ b : ↥S, e a b = 0 := by linarith
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    fun a _ => Finset.sum_nonneg fun b _ => he a b).1 hsum x (Finset.mem_univ x)
  have hy := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => he x b).1 hx y (Finset.mem_univ y)
  simp only [e, if_pos hxy] at hy
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hy)

/-- The local and global edge forms use the same convention when their
vertex sets coincide. -/
theorem finiteClusterForm_crossingClusterVertices_eq_cubeForm (ω : Configuration d)
    (U : TriadicCube d) :
    finiteClusterForm ω (crossingClusterVertices ω U) = cubeForm ω U := by
  classical
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [finiteClusterForm_apply, cubeForm_apply]
  rfl

/-- The Laplacian at a vertex of the finite set. -/
noncomputable def finiteClusterLaplacianAt (ω : Configuration d) (S : Finset (Vertex d))
    (x : ↥S) : Module.Dual ℝ (FiniteClusterFun S) := by
  classical
  exact ∑ y : ↥S, if (openGraph ω).Adj x.1 y.1 then finiteClusterProj y - finiteClusterProj x else 0

/-- Functions on a finite set that are harmonic at its vertices in `T`. -/
noncomputable def finiteClusterHarmonicOn (ω : Configuration d) (S : Finset (Vertex d))
    (T : Set (Vertex d)) : Submodule ℝ (FiniteClusterFun S) :=
  ⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (finiteClusterLaplacianAt ω S x)

theorem mem_finiteClusterHarmonicOn {T : Set (Vertex d)} {u : FiniteClusterFun S} :
    u ∈ finiteClusterHarmonicOn ω S T ↔
      ∀ x : ↥S, x.1 ∈ T → finiteClusterLaplacianAt ω S x u = 0 := by
  simp only [finiteClusterHarmonicOn, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Harmonicity on the vertices of the finite set in the interior of the
original cube. -/
noncomputable def finiteClusterHarmonic (ω : Configuration d) (U : TriadicCube d)
    (S : Finset (Vertex d)) : Submodule ℝ (FiniteClusterFun S) :=
  finiteClusterHarmonicOn ω S {x | U.IsLatticeInterior x}

theorem finiteClusterHarmonic_eq_harmonicOn (ω : Configuration d) (U : TriadicCube d)
    (S : Finset (Vertex d)) :
    finiteClusterHarmonic ω U S = finiteClusterHarmonicOn ω S {x | U.IsLatticeInterior x} := rfl

theorem finiteClusterHarmonic_crossingClusterVertices_eq_cubeHarmonic (ω : Configuration d)
    (U : TriadicCube d) :
    finiteClusterHarmonic ω U (crossingClusterVertices ω U) = cubeHarmonic ω U := rfl

/-- A linear pairing that vanishes at zero energy has a variational minimizer
among functions harmonic at the specified test vertices. -/
theorem exists_finiteClusterHarmonicOn_minimizer (T : Set (Vertex d))
    (ℓ : Module.Dual ℝ (FiniteClusterFun S))
    (hℓ : ∀ u, finiteClusterForm ω S u u = 0 → ℓ u = 0) :
    ∃ u ∈ finiteClusterHarmonicOn ω S T, ∀ w ∈ finiteClusterHarmonicOn ω S T,
      finiteClusterForm ω S w u = ℓ w ∧
      finiteClusterForm ω S u u / 2 - ℓ u ≤ finiteClusterForm ω S w w / 2 - ℓ w := by
  let A := finiteClusterHarmonicOn ω S T
  let B := (finiteClusterForm ω S).compl₁₂ A.subtype A.subtype
  obtain ⟨u, hu⟩ := LinearMap.BilinForm.exists_apply_eq_of_symm B
    (fun u w => finiteClusterForm_symm (u : FiniteClusterFun S) w)
    (ℓ.comp A.subtype) (fun u huu => hℓ u (huu u))
  refine ⟨u, u.2, fun w hw => ⟨hu ⟨w, hw⟩, ?_⟩⟩
  exact LinearMap.BilinForm.quadratic_le_of_apply_eq B
    (fun u w => finiteClusterForm_symm (u : FiniteClusterFun S) w)
    (fun v : A => finiteClusterForm_self_nonneg (v : FiniteClusterFun S))
    (ℓ.comp A.subtype) hu ⟨w, hw⟩

/-- A linear pairing that vanishes at zero energy has a variational
minimizer in the finite cluster's cube-interior harmonic space. -/
theorem exists_finiteClusterHarmonic_minimizer (U : TriadicCube d)
    (ℓ : Module.Dual ℝ (FiniteClusterFun S))
    (hℓ : ∀ u, finiteClusterForm ω S u u = 0 → ℓ u = 0) :
    ∃ u ∈ finiteClusterHarmonic ω U S, ∀ w ∈ finiteClusterHarmonic ω U S,
      finiteClusterForm ω S w u = ℓ w ∧
      finiteClusterForm ω S u u / 2 - ℓ u ≤ finiteClusterForm ω S w w / 2 - ℓ w :=
  exists_finiteClusterHarmonicOn_minimizer {x | U.IsLatticeInterior x} ℓ hℓ

theorem finiteClusterFun_cast_cancel {S T : Finset (Vertex d)} (h : S = T)
    (w : FiniteClusterFun T) :
    cast (congrArg FiniteClusterFun h) (cast (congrArg FiniteClusterFun h.symm) w) = w := by
  subst T
  rfl

theorem finiteClusterForm_cast {S T : Finset (Vertex d)} (h : S = T)
    (u v : FiniteClusterFun S) :
    finiteClusterForm ω T (cast (congrArg FiniteClusterFun h) u)
      (cast (congrArg FiniteClusterFun h) v) = finiteClusterForm ω S u v := by
  subst T
  rfl

theorem finiteClusterEval_cast {S T : Finset (Vertex d)} (h : S = T)
    (u : FiniteClusterFun S) (x : Vertex d) :
    finiteClusterEval T x (cast (congrArg FiniteClusterFun h) u) = finiteClusterEval S x u := by
  subst T
  rfl

/-- The open gradient squared sums to the finite-cluster quadratic energy. -/
theorem sum_gradNormIn_sq_eq_finiteClusterForm {S : Finset (Vertex d)} (u : FiniteClusterFun S) :
    ∑ z ∈ S, gradNormIn (openGraph ω) S (fun x => finiteClusterEval S x u) z ^ 2 =
      finiteClusterForm ω S u u := by
  rw [finiteClusterForm_apply, Finset.mul_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [gradNormIn, Real.sq_sqrt (mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => by
    split_ifs <;> positivity))]
  congr 1
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [finiteClusterEval_apply_of_mem u z.2, finiteClusterEval_apply_of_mem u y.2]
    ring
  · rfl

theorem finiteClusterHarmonicOn_cast_iff {S T : Finset (Vertex d)} (h : S = T)
    (P : Set (Vertex d)) (u : FiniteClusterFun S) :
    cast (congrArg FiniteClusterFun h) u ∈ finiteClusterHarmonicOn ω T P ↔
      u ∈ finiteClusterHarmonicOn ω S P := by
  subst T
  rfl

end Rigidity.Percolation
