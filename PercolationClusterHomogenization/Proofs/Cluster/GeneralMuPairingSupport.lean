import PercolationClusterHomogenization.Proofs.Cluster.GeneralSwitchLocCompare
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedLayerBounds

/-!
# A field pairing supported on a subset of a cube

The volume fraction of the support controls the pairing by a subquadratic
moment of the coarsened gradient.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.Dirichlet

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d}

/-- A field supported on edges starting in `T` pairs only against the
coarsened gradients at those vertices. -/
theorem abs_latticeEdgePairing_le_sum_gradNormIn_of_support
    {S T : Finset (Vertex d)} (hT : T ⊆ S)
    (g : Vertex d → Fin d → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ x i, |g x i| ≤ H)
    (hzero : ∀ x ∈ S, x ∉ T →
      ∀ i : Fin d, x + unit i ∈ S → g x i = 0)
    (f : Vertex d → ℝ) :
    |latticeEdgePairing S g f| ≤ H * √(2 * (d : ℝ)) *
      ∑ x ∈ T, gradNormIn (nearestNeighborGraph d) S f x := by
  classical
  let E (x : Vertex d) (i : Fin d) :=
    if x + unit i ∈ S then g x i * (f (x + unit i) - f x) else 0
  rw [latticeEdgePairing]
  change |∑ x ∈ S, ∑ i, E x i| ≤ _
  have hs : (∑ x ∈ T, ∑ i, E x i) = ∑ x ∈ S, ∑ i, E x i := by
    refine Finset.sum_subset hT fun x hx hxT => ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : x + unit i ∈ S
    · simp only [E, if_pos hi, hzero x hx hxT i hi, zero_mul]
    · simp only [E, if_neg hi]
  rw [← hs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ i, |E x i|) ≤ ∑ i : Fin d,
        H * (if x + unit i ∈ S then |f (x + unit i) - f x| else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [E]
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hg x i) (abs_nonneg _)
      · simp
    _ = H * ∑ i : Fin d, (if x + unit i ∈ S then |f (x + unit i) - f x| else 0) := by
      rw [Finset.mul_sum]
    _ ≤ H * (√(2 * (d : ℝ)) * gradNormIn (nearestNeighborGraph d) S f x) :=
      mul_le_mul_of_nonneg_left (sum_ite_abs_add_unit_sub_le _ _ x) hH
    _ = _ := by ring

/-- The pairing of a supported field is bounded using the normalized
four-thirds moment of the coarsened gradient. -/
theorem abs_latticeEdgePairing_div_le_of_support_four_thirds
    {S T : Finset (Vertex d)} (hT : T ⊆ S)
    (g : Vertex d → Fin d → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ x i, |g x i| ≤ H)
    (hzero : ∀ x ∈ S, x ∉ T →
      ∀ i : Fin d, x + unit i ∈ S → g x i = 0)
    {V : ℝ} (hV : 0 < V) (f : Vertex d → ℝ) :
    |latticeEdgePairing S g f| / V ≤ H * √(2 * (d : ℝ)) *
      (((T.card : ℝ) / V) ^ (1 / 4 : ℝ) *
        ((∑ x ∈ S,
          gradNormIn (nearestNeighborGraph d) S f x ^
            (4 / 3 : ℝ)) / V) ^ (3 / 4 : ℝ)) := by
  let F := gradNormIn (nearestNeighborGraph d) S f
  have hF (x : Vertex d) : 0 ≤ F x := gradNormIn_nonneg _ _ _ _
  have h := abs_latticeEdgePairing_le_sum_gradNormIn_of_support hT g hH hg hzero f
  have hh := sum_nonneg_div_le_card_div_rpow_mul hT F hF (q := 4 / 3)
    (by norm_num) hV
  rw [show (1 : ℝ) - 1 / (4 / 3) = 1 / 4 by norm_num,
    show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at hh
  have hdiv := div_le_div_of_nonneg_right h hV.le
  rw [mul_div_assoc] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_left hh (by positivity))

/-- A field supported on edges starting in `T` pairs only against the
coarsened gradients at those vertices. -/
theorem abs_cubeFieldPairing_le_sum_gradNormIn_of_support
    {T : Finset (Vertex d)} (hT : T ⊆ U.toIntegerCube.vertices)
    (g : Vertex d → Fin d → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ x i, |g x i| ≤ H)
    (hzero : ∀ x ∈ U.toIntegerCube.vertices, x ∉ T →
      ∀ i : Fin d, x + unit i ∈ U.toIntegerCube.vertices → g x i = 0)
    (w : CubeFun ω U) :
    |cubeFieldPairing ω U g w| ≤ H * √(2 * (d : ℝ)) *
      ∑ x ∈ T, gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices (cubeCoarsen ω U w) x := by
  rw [cubeFieldPairing_eq_latticeEdgePairing]
  exact abs_latticeEdgePairing_le_sum_gradNormIn_of_support hT g hH hg hzero (cubeCoarsen ω U w)

/-- The pairing of a supported field is bounded using the normalized
four-thirds moment of the coarsened gradient. -/
theorem abs_cubeFieldPairing_div_le_of_support_four_thirds
    {T : Finset (Vertex d)} (hT : T ⊆ U.toIntegerCube.vertices)
    (g : Vertex d → Fin d → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ x i, |g x i| ≤ H)
    (hzero : ∀ x ∈ U.toIntegerCube.vertices, x ∉ T →
      ∀ i : Fin d, x + unit i ∈ U.toIntegerCube.vertices → g x i = 0)
    (w : CubeFun ω U) :
    |cubeFieldPairing ω U g w| / U.latticeVolume ≤ H * √(2 * (d : ℝ)) *
      (((T.card : ℝ) / U.latticeVolume) ^ (1 / 4 : ℝ) *
        ((∑ x ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices (cubeCoarsen ω U w) x ^
            (4 / 3 : ℝ)) / U.latticeVolume) ^ (3 / 4 : ℝ)) := by
  rw [cubeFieldPairing_eq_latticeEdgePairing]
  exact abs_latticeEdgePairing_div_le_of_support_four_thirds hT g hH hg hzero
    U.latticeVolume_pos (cubeCoarsen ω U w)

end Rigidity.Percolation
