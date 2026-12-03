import PercolationClusterHomogenization.Proofs.Continuum.InteriorCubeDistance
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationApproximation

/-!
# Fitting mollifiers between cubes

A quarter of the boundary distance provides room for an expanded inner cube and
for the supports of sufficiently small mollifiers.
-/

namespace PercolationClusterHomogenization.Continuum

open Set Filter MeasureTheory
open scoped Topology

/-- The boundary distance is bounded by the margins from the inner cube's faces. -/
theorem cubeBoundaryDistance_le_face_margins {d : ℕ} {a b : Point d} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hsub : closure (openCube b t) ⊆ openCube a s) (i : Fin d) :
    cubeBoundaryDistance (openCube a s) (openCube b t) ≤ b i - a i ∧
    cubeBoundaryDistance (openCube a s) (openCube b t) ≤ a i + s - (b i + t) := by
  let D := cubeBoundaryDistance (openCube a s) (openCube b t)
  have hl : ∀ x ∈ closure (openCube b t), D ≤ x i - a i := by
    apply closure_minimal _ (isClosed_le continuous_const ((continuous_apply i).sub continuous_const))
    intro x hx
    have hxout := hsub (subset_closure hx)
    have h := cubeBoundaryDistance_le_dist_face hs hx hxout i (Or.inl rfl)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hxout i).1.le)] at h
    exact h
  have hu : ∀ x ∈ closure (openCube b t), D ≤ a i + s - x i := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.sub (continuous_apply i)))
    intro x hx
    have hxout := hsub (subset_closure hx)
    have h := cubeBoundaryDistance_le_dist_face hs hx hxout i (Or.inr rfl)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hxout i).2.le)] at h
    dsimp [D] at ⊢
    linarith
  have hb : b ∈ closure (openCube b t) := by
    rw [closure_openCube b ht]
    intro j _
    simp only [Set.mem_Icc]
    constructor <;> linarith
  have hbt : (fun j => b j + t) ∈ closure (openCube b t) := by
    rw [closure_openCube b ht]
    intro j _
    simp only [Set.mem_Icc]
    constructor <;> linarith
  exact ⟨hl b hb, hu (fun j => b j + t) hbt⟩

/-- The inner cube is contained in any positive expansion. -/
theorem openCube_subset_expanded {d : ℕ} (b : Point d) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : openCube b t ⊆ openCube (fun i => b i - r) (t + 2 * r) := by
  intro x hx i
  have hi := hx i
  dsimp
  constructor <;> linarith

/-- Points within a quarter-margin of the expanded cube remain in the outer cube. -/
theorem mem_openCube_of_mem_expanded_of_norm_sub_le {d : ℕ} [Nonempty (Fin d)]
    {a b : Point d} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsub : closure (openCube b t) ⊆ openCube a s)
    {x y : Point d}
    (hx : x ∈ openCube (fun i => b i -
      cubeBoundaryDistance (openCube a s) (openCube b t) / 4)
      (t + 2 * (cubeBoundaryDistance (openCube a s) (openCube b t) / 4)))
    (hxy : ‖x - y‖ ≤ cubeBoundaryDistance (openCube a s) (openCube b t) / 4) :
    y ∈ openCube a s := by
  let D := cubeBoundaryDistance (openCube a s) (openCube b t)
  have hD : 0 < D := cubeBoundaryDistance_pos_of_closure_subset hs ht hsub
  have hd : dist x y ≤ D / 4 := by simpa only [dist_eq_norm] using hxy
  intro i
  have hcoord := (dist_pi_le_iff (show 0 ≤ D / 4 by positivity)).1 hd i
  rw [Real.dist_eq, abs_le] at hcoord
  have hm := cubeBoundaryDistance_le_face_margins hs ht hsub i
  have hi := hx i
  dsimp at hi ⊢
  dsimp [D] at hcoord
  constructor <;> linarith [hm.1, hm.2, hcoord.1, hcoord.2]

/-- Eventually each normalized shrinking bump fits between the expanded and outer cubes. -/
theorem eventually_shrinkingBump_fits_openCube {d : ℕ} [Nonempty (Fin d)]
    {a b : Point d} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsub : closure (openCube b t) ⊆ openCube a s) :
    ∀ᶠ n in atTop, ∀ x ∈ openCube (fun i => b i -
      cubeBoundaryDistance (openCube a s) (openCube b t) / 4)
      (t + 2 * (cubeBoundaryDistance (openCube a s) (openCube b t) / 4)),
      ∀ y, x - y ∈ tsupport ((shrinkingBump d n).normed volume) → y ∈ openCube a s := by
  have hr : 0 < cubeBoundaryDistance (openCube a s) (openCube b t) / 4 := by
    have h := cubeBoundaryDistance_pos_of_closure_subset hs ht hsub
    positivity
  filter_upwards [(tendsto_shrinkingBump_rOut d).eventually (eventually_lt_nhds hr)] with n hn x hx y hy
  apply mem_openCube_of_mem_expanded_of_norm_sub_le hs ht hsub hx
  have hball : x - y ∈ Metric.closedBall (0 : Point d) (shrinkingBump d n).rOut := by
    rw [tsupport_shrinkingBump_normed] at hy
    exact hy
  have hnorm : ‖x - y‖ ≤ (shrinkingBump d n).rOut := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  exact hnorm.trans hn.le

end PercolationClusterHomogenization.Continuum
