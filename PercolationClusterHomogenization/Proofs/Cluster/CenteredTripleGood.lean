import PercolationClusterHomogenization.Proofs.Cluster.MeyersPlanarBox
import PercolationClusterHomogenization.Proofs.Partition.Translation
import PercolationClusterHomogenization.Percolation.TriadicWellConnectedLocality

/-!
# Geometric tests for a centered triple

The triple of a triadic cube need not itself belong to the original triadic grid.
We represent it by translating the integer cube at the origin, and pull the
configuration back to the origin for the well-connectedness tests. The existing
`goodCubes` family imposes an additional scale cutoff: it only includes cubes
of scale at least three, whereas the geometric definition permits scale one.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb.Percolation Rigidity.Percolation

variable {d : ℕ}

/-- The centered triple as a literal translate of the origin cube. -/
theorem enlSquare_eq_origin_shift (k : ℕ) (y : Vertex d) :
    enlSquare k y = ((⟨k + 1, 0⟩ : TriadicCube d).toIntegerCube).shift (center k y) := by
  have h : (3 : ℤ) ^ (k + 1) / 2 = halfSide (k + 1) := by
    have h' := two_mul_halfSide_add_one (k + 1)
    omega
  simp only [enlSquare, IntegerCube.shift, TriadicCube.toIntegerCube,
    TriadicCube.side, Pi.zero_apply, mul_zero, zero_sub, h]
  congr 1
  funext i
  simp only [Pi.add_apply]
  omega

/-- Each child of the translated triple lies on the original grid at scale `k`. -/
theorem origin_child_toIntegerCube_shift (k : ℕ) (y : Vertex d)
    (digits : Fin d → Fin 3) :
    (((⟨k + 1, 0⟩ : TriadicCube d).child digits).shift (center k y)).toIntegerCube =
      ((⟨k + 1, 0⟩ : TriadicCube d).child digits).toIntegerCube.shift (center k y) := by
  apply TriadicCube.toIntegerCube_shift
  intro i
  change (3 : ℤ) ^ (k + 1 - 1) ∣ (3 : ℤ) ^ k * idx k y i
  simpa only [Nat.add_sub_cancel] using dvd_mul_right ((3 : ℤ) ^ k) (idx k y i)

/-- Well-connectedness of each aligned child can be tested in the original configuration. -/
theorem origin_child_wellConnectedIn_translation_iff (ω : Configuration d) (k : ℕ)
    (y : Vertex d) (digits : Fin d → Fin 3) :
    let Q := (⟨k + 1, 0⟩ : TriadicCube d).child digits
    (Q.shift (center k y)).wellConnectedIn
        (Q.shift (center k y)).threeQuarterCube.vertices ω ↔
      Q.wellConnectedIn Q.threeQuarterCube.vertices
        (configurationTranslation (-center k y) ω) := by
  have hc : ∀ i, ((⟨k + 1, 0⟩ : TriadicCube d).child digits).side ∣ center k y i := by
    intro i
    change (3 : ℤ) ^ (k + 1 - 1) ∣ (3 : ℤ) ^ k * idx k y i
    simpa only [Nat.add_sub_cancel] using dvd_mul_right ((3 : ℤ) ^ k) (idx k y i)
  have h := TriadicCube.shift_wellConnectedIn_translation_iff hc
    (configurationTranslation (-center k y) ω)
  simpa only [configurationTranslation_add, add_neg_cancel, configurationTranslation_zero] using h

/-- Geometric goodness of `3□`, tested after translating its center to the origin.
The tests use the lattice three-quarter cubes and include the origin cube and all its children. -/
def centeredTripleGood (ω : Configuration d) (k : ℕ) (y : Vertex d) : Prop :=
  (⟨k + 1, 0⟩ : TriadicCube d) ∈ TriadicCube.goodOfWellConnected
    (TriadicCube.wellConnectedFamily (fun Q => Q.threeQuarterCube.vertices)
      (configurationTranslation (-center k y) ω))

/-- The geometric tests are the cube and child well-connectedness conditions. -/
theorem centeredTripleGood_iff (ω : Configuration d) (k : ℕ) (y : Vertex d) :
    centeredTripleGood ω k y ↔
      let Q : TriadicCube d := ⟨k + 1, 0⟩
      let ω₀ := configurationTranslation (-center k y) ω
      Q.wellConnectedIn Q.threeQuarterCube.vertices ω₀ ∧
        ∀ digits, (Q.child digits).wellConnectedIn
          (Q.child digits).threeQuarterCube.vertices ω₀ := by
  simp only [centeredTripleGood, TriadicCube.goodOfWellConnected,
    TriadicCube.wellConnectedFamily, Set.mem_setOf_eq, Nat.zero_lt_succ, true_and]

/-- At scale at least three the cutoff in `goodCubes` is automatic for the cube and its children. -/
theorem centeredTripleGood_iff_mem_goodCubes (ω : Configuration d) {k : ℕ}
    (hk : 2 ≤ k) (y : Vertex d) :
    centeredTripleGood ω k y ↔
      (⟨k + 1, 0⟩ : TriadicCube d) ∈
        TriadicCube.goodCubes (configurationTranslation (-center k y) ω) := by
  simp only [centeredTripleGood, TriadicCube.goodOfWellConnected,
    TriadicCube.wellConnectedFamily, TriadicCube.goodCubes, TriadicCube.wellConnectedCubes,
    Set.mem_setOf_eq, Nat.zero_lt_succ, true_and, TriadicCube.child]
  have h : 2 ≤ k + 1 := by omega
  have hc : 2 ≤ k + 1 - 1 := by omega
  simp only [h, hc, true_and]

/-- The cutoff prevents membership of the origin triple when `k < 2`. -/
theorem origin_triple_not_mem_goodCubes (ω : Configuration d) {k : ℕ} (hk : k < 2) :
    (⟨k + 1, 0⟩ : TriadicCube d) ∉ TriadicCube.goodCubes ω := by
  intro h
  have hs := TriadicCube.three_le_scale_of_mem_goodCubes h
  change 3 ≤ k + 1 at hs
  omega

/-- Geometric goodness is determined by open edges in the translated threefold
    enlargement of the triple. -/
theorem centeredTripleGood_congr {ω ω' : Configuration d} (k : ℕ) (y : Vertex d)
    (h : ∀ x ∈ (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
      ∀ z ∈ (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple,
        (openGraph ω).Adj (x + center k y) (z + center k y) ↔
          (openGraph ω').Adj (x + center k y) (z + center k y)) :
    centeredTripleGood ω k y ↔ centeredTripleGood ω' k y := by
  apply TriadicCube.mem_goodOfWellConnected_congr
    (interior := fun Q => Q.threeQuarterCube.vertices)
  · intro Q
    exact Q.threeQuarterCube_subset_envelope.trans Q.threeQuarterEnvelope_subset
  · intro x hx z hz
    have h₁ := openGraph_adj_translation_iff (-center k y) ω (x + center k y)
      (z + center k y)
    have h₂ := openGraph_adj_translation_iff (-center k y) ω' (x + center k y)
      (z + center k y)
    simp only [add_neg_cancel_right] at h₁ h₂
    exact h₁.trans ((h x hx z hz).trans h₂.symm)

end Rigidity.Proofs.Cluster
