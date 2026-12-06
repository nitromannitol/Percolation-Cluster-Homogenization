import PercolationClusterHomogenization.Proofs.Conductance.Environment
import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterVariations

/-!
# The weighted Dirichlet form, the operator `−∇·a∇` and the flux

For an environment `a` with conductances in `{0} ∪ [λ, 1]` and functions on a finite set `S` of
vertices: the coefficient `1_{x ∼ y} a({x, y})` (`edgeConductance`), the Dirichlet form
`⟨∇u, a∇v⟩_S = ½ Σ_{x, y ∈ S, x ∼ y} (u(x) − u(y)) a({x, y}) (v(x) − v(y))` (AD18.tex:317–320,
`envForm`), the operator `(−∇·a∇u)(x) = Σ_{y ∈ S, y ∼ x} a({x, y}) (u(x) − u(y))` with the sign of
the source (AD18.tex:322–325, `envOperatorAt`) and the flux pairing
`⟨p, a∇v⟩_S = ½ Σ_{x, y ∈ S, x ∼ y} p·(x − y) a({x, y}) (v(x) − v(y))` (AD18.tex:300–302, 311,
1749, `envFlux`). The sums run over ordered pairs, so with the factor `½` each edge is counted once
(the normalization of line 320). The coefficient lies in `[0, 1]`, is at least `λ` on occupied
edges and vanishes on the other pairs.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- A conductance is `0` or lies in `[λ, 1]`; a nonpositive one is `0`. -/
theorem eq_zero_of_mem_conductanceValues_of_not_pos {x : ℝ} (hx : x ∈ conductanceValues lam)
    (h : ¬ 0 < x) : x = 0 := by
  rcases hx with hx | hx
  · exact hx
  · exact absurd (lt_of_lt_of_le lam.2.1 hx.1) h

/-- A positive conductance lies in `[λ, 1]`. -/
theorem mem_Icc_of_mem_conductanceValues_of_pos {x : ℝ} (hx : x ∈ conductanceValues lam)
    (h : 0 < x) : x ∈ Set.Icc (lam : ℝ) 1 := by
  rcases hx with hx | hx
  · exact absurd (Set.mem_singleton_iff.1 hx ▸ h) (lt_irrefl 0)
  · exact hx

/-- A conductance lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_conductanceValues {x : ℝ} (hx : x ∈ conductanceValues lam) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with hx | hx
  · rw [Set.mem_singleton_iff.1 hx]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨lam.2.1.le.trans hx.1, hx.2⟩

open scoped Classical in
/-- AD18.tex:297, 320, 324: the coefficient `1_{x ∼ y} a({x, y})` of the pair `(x, y)` in the
sums of the Dirichlet form and of the operator; the factor `1_{x ∼ y}` is the index restriction
`x ∼ y` of those sums, not a value of `a`. -/
noncomputable def edgeConductance (a : Environment d lam) (x y : Vertex d) : ℝ :=
  if h : (nearestNeighborGraph d).Adj x y then (a (bondOfAdjacent h) : ℝ) else 0

/-- The edge conductance is symmetric. -/
theorem edgeConductance_symm (a : Environment d lam) (x y : Vertex d) :
    edgeConductance a x y = edgeConductance a y x := by
  classical
  unfold edgeConductance
  by_cases h : (nearestNeighborGraph d).Adj x y
  · rw [dif_pos h, dif_pos h.symm, bondOfAdjacent_symm]
  · rw [dif_neg h, dif_neg fun h' => h h'.symm]

open scoped Classical in
/-- The edge conductance vanishes unless the vertices are adjacent in the open graph. -/
theorem edgeConductance_eq_ite_openGraph (a : Environment d lam) (x y : Vertex d) :
    edgeConductance a x y =
      if (openGraph (openEdges a)).Adj x y then edgeConductance a x y else 0 := by
  by_cases ho : (openGraph (openEdges a)).Adj x y
  · rw [if_pos ho]
  · rw [if_neg ho]
    unfold edgeConductance
    by_cases h : (nearestNeighborGraph d).Adj x y
    · rw [dif_pos h]
      refine eq_zero_of_mem_conductanceValues_of_not_pos (a (bondOfAdjacent h)).2 fun hpos => ?_
      exact ho ⟨h, decide_eq_true hpos⟩
    · rw [dif_neg h]

/-- The conductance of an open edge is at least `λ`. -/
theorem lam_le_edgeConductance (a : Environment d lam) {x y : Vertex d}
    (h : (openGraph (openEdges a)).Adj x y) : (lam : ℝ) ≤ edgeConductance a x y := by
  classical
  obtain ⟨hadj, ho⟩ := h
  unfold edgeConductance
  rw [dif_pos hadj]
  exact (mem_Icc_of_mem_conductanceValues_of_pos (a (bondOfAdjacent hadj)).2
    (of_decide_eq_true ho)).1

/-- The edge conductance lies in `[0, 1]`. -/
theorem edgeConductance_mem_Icc (a : Environment d lam) (x y : Vertex d) :
    edgeConductance a x y ∈ Set.Icc 0 1 := by
  classical
  unfold edgeConductance
  by_cases h : (nearestNeighborGraph d).Adj x y
  · rw [dif_pos h]
    exact mem_Icc_of_mem_conductanceValues (a (bondOfAdjacent h)).2
  · rw [dif_neg h]
    exact ⟨le_rfl, zero_le_one⟩

/-- The coefficient vanishes on pairs that are not lattice neighbours. -/
theorem edgeConductance_eq_zero_of_not_adj (a : Environment d lam) {x y : Vertex d}
    (h : ¬ (nearestNeighborGraph d).Adj x y) : edgeConductance a x y = 0 := by
  classical
  unfold edgeConductance
  rw [dif_neg h]

/-- Evaluation of a function on `S` at a point of `S`. -/
theorem finiteClusterEval_coe {S : Finset (Vertex d)} (u : FiniteClusterFun S) (x : ↥S) :
    finiteClusterEval S x.1 u = u x :=
  finiteClusterEval_apply_of_mem u x.2

/-- AD18.tex:317–320: the Dirichlet form
`⟨∇u, a∇v⟩_S = ½ Σ_{x, y ∈ S, x ∼ y} (u(x) − u(y)) a({x, y}) (v(x) − v(y))` of functions on a
finite set `S`. The sum runs over ordered pairs, so with the factor `½` each edge of `S` is counted
once (the normalization of line 320). -/
noncomputable def envForm (a : Environment d lam) (S : Finset (Vertex d)) :
    LinearMap.BilinForm ℝ (FiniteClusterFun S) :=
  (1 / 2 : ℝ) • ∑ x : ↥S, ∑ y : ↥S, edgeConductance a x.1 y.1 •
    (LinearMap.mul ℝ ℝ).compl₁₂ (finiteClusterEval S x.1 - finiteClusterEval S y.1)
      (finiteClusterEval S x.1 - finiteClusterEval S y.1)

/-- The explicit formula for the weighted Dirichlet form. -/
theorem envForm_apply (a : Environment d lam) (S : Finset (Vertex d))
    (u v : FiniteClusterFun S) :
    envForm a S u v =
      (1 / 2 : ℝ) * ∑ x : ↥S, ∑ y : ↥S, (u x - u y) * edgeConductance a x.1 y.1 * (v x - v y) := by
  simp only [envForm, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.sub_apply,
    finiteClusterEval_coe]
  ring

/-- The weighted Dirichlet form is symmetric. -/
theorem envForm_symm (a : Environment d lam) (S : Finset (Vertex d)) (u v : FiniteClusterFun S) :
    envForm a S u v = envForm a S v u := by
  rw [envForm_apply, envForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The weighted Dirichlet form is nonnegative on the diagonal. -/
theorem envForm_self_nonneg (a : Environment d lam) (S : Finset (Vertex d))
    (u : FiniteClusterFun S) : 0 ≤ envForm a S u u := by
  rw [envForm_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  have h : (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) =
      edgeConductance a x.1 y.1 * (u x - u y) ^ 2 := by ring
  rw [h]
  exact mul_nonneg (edgeConductance_mem_Icc a x.1 y.1).1 (sq_nonneg _)

/-- AD18.tex:322–325: the elliptic operator
`(−∇·a∇u)(x) = Σ_{y ∈ S, y ∼ x} a({x, y}) (u(x) − u(y))` at a point `x` of `S`, with the sign
of the source. -/
noncomputable def envOperatorAt (a : Environment d lam) (S : Finset (Vertex d)) (x : ↥S) :
    Module.Dual ℝ (FiniteClusterFun S) :=
  ∑ y : ↥S, edgeConductance a x.1 y.1 • (finiteClusterEval S x.1 - finiteClusterEval S y.1)

/-- The explicit formula for the weighted operator at a vertex. -/
theorem envOperatorAt_apply (a : Environment d lam) (S : Finset (Vertex d)) (x : ↥S)
    (u : FiniteClusterFun S) :
    envOperatorAt a S x u = ∑ y : ↥S, edgeConductance a x.1 y.1 * (u x - u y) := by
  simp only [envOperatorAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    smul_eq_mul, finiteClusterEval_coe]

/-- AD18.tex:300–302, 311, 1749: the flux pairing
`⟨p, a∇v⟩_S = ½ Σ_{x, y ∈ S, x ∼ y} p·(x − y) a({x, y}) (v(x) − v(y))`, each edge counted once
(the normalization of line 320; the generic pairing of line 311 counts each edge twice). -/
noncomputable def envFlux (a : Environment d lam) (S : Finset (Vertex d)) (p : Fin d → ℝ) :
    Module.Dual ℝ (FiniteClusterFun S) :=
  (1 / 2 : ℝ) • ∑ x : ↥S, ∑ y : ↥S,
    ((∑ i, p i * ((x.1 i : ℝ) - y.1 i)) * edgeConductance a x.1 y.1) •
      (finiteClusterEval S x.1 - finiteClusterEval S y.1)

/-- The explicit formula for the flux of a slope. -/
theorem envFlux_apply (a : Environment d lam) (S : Finset (Vertex d)) (p : Fin d → ℝ)
    (v : FiniteClusterFun S) :
    envFlux a S p v = (1 / 2 : ℝ) * ∑ x : ↥S, ∑ y : ↥S,
      (∑ i, p i * ((x.1 i : ℝ) - y.1 i)) * edgeConductance a x.1 y.1 * (v x - v y) := by
  simp only [envFlux, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    smul_eq_mul, finiteClusterEval_coe]

end Rigidity.Conductance
