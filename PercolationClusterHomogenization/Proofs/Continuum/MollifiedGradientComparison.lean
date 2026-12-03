import PercolationClusterHomogenization.Proofs.Continuum.LemmaSixFourPointwise

/-!
# Gradient comparison for the mollified boundary datum

The derivative of the mollification is controlled by the lattice gradients of
its actual boundary interpolation in the unit neighborhood of each cube vertex.
-/

open LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped Classical

namespace Rigidity.Continuum

variable {d m : ℕ} {ω : Configuration d}

/-- The gradient of the mollified cube datum is bounded by the unit-neighborhood
sum of the lattice gradients of the same boundary datum. -/
theorem norm_gradient_mollifiedCubeDatum_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {x : Vertex d}
    (hx : x ∈ (originCube d m).toIntegerCube.vertices) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closedCube m) (hyx : ∀ i, |y i - (x i : ℝ)| ≤ 1 / 2) :
    let U := originCube d m
    let D := U.toIntegerCube.vertices
    let f := cubeDatum hd hP m hU u
    ‖gradient (cellMollification D f ρ.toFun) y‖ ≤
      ρ.gradientSup * ∑ z ∈ donorUnitVertices m x,
        gradNormIn (nearestNeighborGraph d) D f z := by
  let U := originCube d m
  let D := U.toIntegerCube.vertices
  let f := cubeDatum hd hP m hU u
  let K := ∑ z ∈ donorUnitVertices m x, gradNormIn (nearestNeighborGraph d) D f z
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => gradNormIn_nonneg _ _ _ _
  have hcover : ∀ t ∈ Function.support ρ.toFun, ∃ z ∈ D, y - t ∈ unitCell z := by
    intro t ht
    exact exists_latticeCell_of_sub_mem_halfUnitBox m hy
      (ρ.tsupport_subset (subset_closure ht))
  have hdonor : ∀ z ∈ D, (∀ i, |(z i : ℝ) - (x i : ℝ)| ≤ 1) →
      |f z - f x| ≤ K := by
    intro z hz hzx
    have hzxi (i : Fin d) : |z i - x i| ≤ 1 := by exact_mod_cast hzx i
    exact abs_sub_le_donorUnitGradientSum f hx hz hzxi
  simpa only [gradient, LinearIsometryEquiv.norm_map] using
    norm_fderiv_cellMollification_le_of_donors D f ρ x y hK hyx hcover hdonor

/-- A unit neighborhood contains at most `3^d` lattice vertices. -/
theorem card_donorUnitVertices_le (m : ℕ) (x : Vertex d) :
    (donorUnitVertices m x).card ≤ 3 ^ d := by
  let S : Finset (Vertex d) := Fintype.piFinset fun i => Finset.Icc (x i - 1) (x i + 1)
  have hsub : donorUnitVertices m x ⊆ S := by
    intro z hz
    rw [Fintype.mem_piFinset]
    intro i
    have h := abs_le.mp ((Finset.mem_filter.mp hz).2 i)
    exact Finset.mem_Icc.mpr (by omega)
  have hcard : S.card = 3 ^ d := by
    dsimp only [S]
    rw [Fintype.card_piFinset]
    have h (i : Fin d) : (Finset.Icc (x i - 1) (x i + 1)).card = 3 := by
      rw [Int.card_Icc]
      have he : x i + 1 + 1 - (x i - 1) = (3 : ℤ) := by ring
      rw [he]
      rfl
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- Summing a nonnegative field over unit neighborhoods costs at most `3^d`. -/
theorem sum_donorUnitVertices_le (m : ℕ) (a : Vertex d → ℝ)
    (ha : ∀ z, 0 ≤ a z) :
    ∑ x ∈ (originCube d m).toIntegerCube.vertices, ∑ z ∈ donorUnitVertices m x, a z ≤
      (3 : ℝ) ^ d * ∑ z ∈ (originCube d m).toIntegerCube.vertices, a z := by
  let D := (originCube d m).toIntegerCube.vertices
  have heq : (∑ x ∈ D, ∑ z ∈ donorUnitVertices m x, a z) =
      ∑ z ∈ D, (donorUnitVertices m z).card * a z := by
    calc
      _ = ∑ x ∈ D, ∑ z ∈ D, if ∀ i, |z i - x i| ≤ 1 then a z else 0 := by
        simp only [donorUnitVertices, Finset.sum_filter, D, originCube]
      _ = ∑ z ∈ D, ∑ x ∈ D, if ∀ i, |z i - x i| ≤ 1 then a z else 0 :=
        Finset.sum_comm
      _ = ∑ z ∈ D, ∑ x ∈ donorUnitVertices m z, a z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [donorUnitVertices, Finset.sum_filter, abs_sub_comm, D, originCube]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  rw [heq, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_donorUnitVertices_le m z) (ha z)

/-- The half-edge gradient of the boundary datum is controlled by its forward-edge increments. -/
theorem sum_gradNormIn_cubeDatum_rpow_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    let D := (originCube d m).toIntegerCube.vertices
    let f := cubeDatum hd hP m hU u
    ∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D f x ^ s ≤
      (2 : ℝ) * (2 * (d : ℝ)) ^ (s - 1) *
        ∑ x ∈ D, ∑ j : Fin d, (if x + LatticeProb.unit j ∈ D then
          |f (x + LatticeProb.unit j) - f x| ^ s else 0) := by
  let D := (originCube d m).toIntegerCube.vertices
  let f := cubeDatum hd hP m hU u
  have h := sum_sum_openAdj_eq_two_mul_sum_unit (ω := allOpen d) D
    (fun x y => |f x - f y| ^ s) (fun x y => by rw [abs_sub_comm])
  simp only [openGraph_allOpen] at h
  have hadj (x : Vertex d) (j : Fin d) :
      (nearestNeighborGraph d).Adj x (x + LatticeProb.unit j) :=
    LatticeProb.Graph.Zd.adj_iff.mpr ⟨j, Or.inl rfl⟩
  simp only [hadj, and_true] at h
  calc
    _ ≤ ∑ x ∈ D, (2 * (d : ℝ)) ^ (s - 1) *
        ∑ y ∈ D, if (nearestNeighborGraph d).Adj x y then |f x - f y| ^ s else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        gradNormIn_rpow_le (nearestNeighborGraph d) D f x hs
          (D := 2 * d) (LatticeProb.Graph.Zd.degree_eq x).le
    _ = (2 * (d : ℝ)) ^ (s - 1) *
        ∑ x ∈ D, ∑ y ∈ D, if (nearestNeighborGraph d).Adj x y then |f x - f y| ^ s else 0 := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [h]
      simp only [D, f, abs_sub_comm]
      ring

/-- The power of the continuum gradient is controlled by the sum of the
powers of the lattice gradients of the boundary datum in the unit neighborhood. -/
theorem norm_gradient_mollifiedCubeDatum_rpow_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {x : Vertex d}
    (hx : x ∈ (originCube d m).toIntegerCube.vertices) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closedCube m) (hyx : ∀ i, |y i - (x i : ℝ)| ≤ 1 / 2)
    {s : ℝ} (hs : 1 ≤ s) :
    let U := originCube d m
    let D := U.toIntegerCube.vertices
    let f := cubeDatum hd hP m hU u
    ‖gradient (cellMollification D f ρ.toFun) y‖ ^ s ≤
      ρ.gradientSup ^ s * ((donorUnitVertices m x).card : ℝ) ^ (s - 1) *
        ∑ z ∈ donorUnitVertices m x, gradNormIn (nearestNeighborGraph d) D f z ^ s := by
  let D := (originCube d m).toIntegerCube.vertices
  let f := cubeDatum hd hP m hU u
  let S := donorUnitVertices m x
  let g := gradNormIn (nearestNeighborGraph d) D f
  have hg : ∀ z, 0 ≤ g z := fun _ => gradNormIn_nonneg _ _ _ _
  have h := norm_gradient_mollifiedCubeDatum_le hd hP hU u ρ hx hy hyx
  change ‖gradient (cellMollification D f ρ.toFun) y‖ ≤ ρ.gradientSup * ∑ z ∈ S, g z at h
  calc
    _ ≤ (ρ.gradientSup * ∑ z ∈ S, g z) ^ s :=
      Real.rpow_le_rpow (norm_nonneg _) h (by linarith)
    _ = ρ.gradientSup ^ s * (∑ z ∈ S, g z) ^ s :=
      Real.mul_rpow ρ.gradientSup_nonneg (Finset.sum_nonneg fun z _ => hg z)
    _ ≤ ρ.gradientSup ^ s * (((S.card : ℝ) ^ (s - 1)) * ∑ z ∈ S, g z ^ s) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S hs (fun z _ => hg z))
        (Real.rpow_nonneg ρ.gradientSup_nonneg _)
    _ = _ := by ring

end Rigidity.Continuum
