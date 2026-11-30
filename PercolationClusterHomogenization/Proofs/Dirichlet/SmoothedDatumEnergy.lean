import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralMesoscopicSlopeEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.MovingSlopeEnergySums
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingDomain
import PercolationClusterHomogenization.Proofs.Dirichlet.EnlargedClusterEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.SubquadraticDatumFixedScale

/-!
# Energy and moments of the smoothed datum
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- A subquadratic edge sum on interior starting sites is bounded by the parent datum sum. -/
theorem sum_interior_anchor_grad_rpow_le (hd : 0 < d) (hP : PartitionEvent ω) {m : ℕ}
    (hU : PartitionResolved ω ⟨m, 0⟩) (u : Vertex d → ℝ) (B : Finset (Vertex d))
    (hB : ∀ y ∈ B, y ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube ∧
      ∀ j : Fin d, y + unit j ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
    (t : ℝ) :
    ∑ y ∈ B, ∑ j : Fin d, |u (partitionAnchor ω (y + unit j)) - u (partitionAnchor ω y)| ^ t ≤
      innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube (cubeDatum hd hP m hU u) t := by
  let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  let w := cubeDatum hd hP m hU u
  have hsub : B ⊆ Q.vertices := fun y hy => (mem_filter.1 (hB y hy).1).1
  unfold innerRpowSum
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun y _ _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity))
  refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun j _ => ?_
  have hyj : y + unit j ∈ Q.vertices := (mem_filter.1 ((hB y hy).2 j)).1
  rw [if_pos hyj, cubeDatum_of_mem_cubeInterior hd hP hU u (hB y hy).1,
    cubeDatum_of_mem_cubeInterior hd hP hU u ((hB y hy).2 j)]

/-- The energy of a smoothed datum on an origin cube is bounded by the original
cluster energy plus the parent's energy in the enlarged boundary layer and the slope
error. The same pointwise comparison controls higher moments of the smoothed energy. -/
theorem smoothed_datum_energy_le_of_subquadratic (hd : 0 < d) (hP : PartitionEvent ω)
    {m n k k₀ : ℕ} (hkn : k ≤ n) (hkm : k ≤ m + 1) (hk₀k : k₀ ≤ k)
    (hN : 3 ^ n + 2 ≤ (3 : ℕ) ^ m)
    (hU : PartitionResolved ω ⟨m + 1, 0⟩) (hQ : PartitionResolved ω ⟨m, 0⟩)
    (hcap : ∀ y ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices, (partitionCube ω y).scale ≤ k₀)
    {u : Vertex d → ℝ}
    (hu : (fun y : ↥(crossingClusterVertices ω ⟨m + 1, 0⟩) => u y) ∈ cubeHarmonic ω ⟨m + 1, 0⟩)
    {σ ε ξ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hξ : 0 < ξ) (hc : 0 < 1 - 2 * ε * σ - ξ)
    (hconv : ∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m + 1, 0⟩ : TriadicCube d).vertices →
      ∀ q : Fin d → ℝ, |(∑ j, q j ^ 2 / σ) / 2 + cubeMu ω T q| ≤ ε * ∑ j, q j ^ 2)
    {t q F : ℝ} (ht : 1 < t) (hq : 1 ≤ q) :
    let T : TriadicCube d := ⟨m, 0⟩
    let U : TriadicCube d := ⟨m + 1, 0⟩
    let Q := T.toIntegerCube
    let N := (3 : ℕ) ^ n
    let K := (3 : ℕ) ^ k
    let M := (3 : ℕ) ^ (n - k) - 1
    let B := (cornerCube Q.corner (Q.size + N)).vertices
    let C := Q.vertices \ cubeLayer Q (3 ^ (k₀ + 1) + 2)
    let v := cubeAverage N (fun y => u (partitionAnchor ω y))
    let e := cubeEnergy ω U u
    let c := 1 - 2 * ε * σ - ξ
    let β := (1 - ((M * K : ℕ) : ℝ) ^ d / (N : ℝ) ^ d) ^ (1 - 1 / t) +
      (1 / (K : ℝ)) ^ (1 - 1 / t)
    let J := (d : ℝ) * σ * (β * F ^ (1 / t)) ^ 2 / ξ
    innerRpowSum U.toIntegerCube (cubeDatum hd hP (m + 1) hU u) t / (N : ℝ) ^ d ≤ F →
      c * innerEdgeEnergy (constCond fun _ => σ) Q v ≤
        innerEdgeEnergy (cubeCond ω T) Q u + ∑ x ∈ B \ C, e x + Q.vertices.card * J ∧
      (∑ x ∈ Q.vertices, (∑ j : Fin d, σ * (v (x + unit j) - v x) ^ 2) ^ q) ≤
        c ^ (-q) * (2 : ℝ) ^ (q - 1) * ((∑ y ∈ B, e y ^ q) + Q.vertices.card * J ^ q) := by
  dsimp only
  intro hFbound
  let T : TriadicCube d := ⟨m, 0⟩
  let U : TriadicCube d := ⟨m + 1, 0⟩
  let Q := T.toIntegerCube
  let N := (3 : ℕ) ^ n
  let K := (3 : ℕ) ^ k
  let M := (3 : ℕ) ^ (n - k) - 1
  let B := (cornerCube Q.corner (Q.size + N)).vertices
  let C := Q.vertices \ cubeLayer Q (3 ^ (k₀ + 1) + 2)
  let w := fun y => u (partitionAnchor ω y)
  let v := cubeAverage N w
  let e := cubeEnergy ω U u
  let c := 1 - 2 * ε * σ - ξ
  let β := (1 - ((M * K : ℕ) : ℝ) ^ d / (N : ℝ) ^ d) ^ (1 - 1 / t) +
    (1 / (K : ℝ)) ^ (1 - 1 / t)
  let J := (d : ℝ) * σ * (β * F ^ (1 / t)) ^ 2 / ξ
  let g (x : Vertex d) := ∑ j : Fin d, σ * (v (x + unit j) - v x) ^ 2
  have hg : ∀ x, 0 ≤ g x := fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg hσ.le (sq_nonneg _)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hB (x : Vertex d) (hx : x ∈ Q.vertices) : (cornerCube x N).vertices ⊆ B :=
    cornerCube_subset_enlarge_of_mem Q N hx
  have hinside := enlarged_origin_mem_parent_interior (d := d) (m := m) (N := N) hN
  have hmoment := sum_interior_anchor_grad_rpow_le hd hP hU u B hinside t
  have hpoint (x : Vertex d) (hx : x ∈ Q.vertices) : c * g x ≤ cubeAverage N e x + J := by
    have hx' := origin_vertices_subset_parent_trim_core (d := d) (m := m) (N := N) hN hx
    have htest := cube_slope_energy_le_of_subquadratic hd hP hkn hkm
      (fun y hy => (hcap y hy).trans hk₀k) hu hσ hε hξ hconv (r := 0) hx' (F := F) ht
    dsimp only at htest
    have hs (j : Fin d) : (∑ y ∈ (cornerCube x N).vertices, |w (y + unit j) - w y| ^ t) /
        (N : ℝ) ^ d ≤ F := by
      refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hFbound
      refine (Finset.sum_le_sum_of_subset_of_nonneg (hB x hx)
        (fun y _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans ?_
      refine (Finset.sum_le_sum fun y _ => Finset.single_le_sum
        (fun l _ => Real.rpow_nonneg (abs_nonneg (w (y + unit l) - w y)) _) (Finset.mem_univ j)).trans hmoment
    have havg (j : Fin d) : v (x + unit j) - v x = cubeSlope N w x j :=
      cubeAverage_add_unit_sub N w x j
    simpa only [g, havg] using htest hs
  have hsum := sum_of_le_cubeAverage_add Q.vertices B hNpos e g (cubeEnergy_nonneg U u)
    (fun x _ => hg x) hc hJ hq hB hpoint
  have hcomp := sum_cubeEnergy_le_innerEdgeEnergy_add_sdiff hd hP hU hQ hcap B u
  have hinner : innerEdgeEnergy (constCond fun _ => σ) Q v ≤ ∑ x ∈ Q.vertices, g x := by
    rw [innerEdgeEnergy_eq_sum_ite]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
    simp only [constCond]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hσ.le (sq_nonneg _)
  exact ⟨((mul_le_mul_of_nonneg_left hinner hc.le).trans hsum.1).trans
    (add_le_add_left hcomp _), hsum.2⟩

end Rigidity.Dirichlet
