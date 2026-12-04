import PercolationClusterHomogenization.Proofs.Cluster.CenteredTripleGood

/-!
# Rounded centered three-quarter cubes

The three-quarter dilation has the rounded side length and is centered at the
geometric center. Its lattice points select the same tests as the integer cube.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb.Percolation Rigidity.Percolation

variable {d : ℕ}

/-- The natural quotient is the floor of the real three-quarter side. -/
theorem floor_three_quarter_side (n : ℕ) :
    ⌊((3 * 3 ^ n : ℕ) : ℝ) / 4⌋₊ = 3 * 3 ^ n / 4 := by
  exact Nat.floor_div_eq_div (3 * 3 ^ n) 4

/-- The powers of three alternate between one and three modulo eight. -/
theorem three_pow_mod_eight (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- The rounded three-quarter side of a triadic cube is even. -/
theorem rounded_three_quarter_even (n : ℕ) : (3 * 3 ^ n / 4) % 2 = 0 := by
  have h := three_pow_mod_eight (n + 1)
  have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; omega
  rw [hp] at h
  have hdiv := Nat.mod_add_div (3 * 3 ^ n) 8
  have hdiv4 := Nat.mod_add_div (3 * 3 ^ n) 4
  have hdiv2 := Nat.mod_add_div (3 * 3 ^ n / 4) 2
  have hmod4 := Nat.mod_lt (3 * 3 ^ n) (by omega : 0 < 4)
  have hmod2 := Nat.mod_lt (3 * 3 ^ n / 4) (by omega : 0 < 2)
  omega

/-- The half-open lattice cube of rounded three-quarter side, centered at the
geometric center of `Q` translated by `c`. -/
def sourceThreeQuarter (Q : TriadicCube d) (c : Vertex d) : Set (Vertex d) :=
  {x | ∀ i, -((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ) ≤ 2 * (x i - (Q.center i + c i)) ∧
    2 * (x i - (Q.center i + c i)) < ((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ)}

/-- The rounded source cube is the translated integer three-quarter cube. -/
theorem sourceThreeQuarter_eq (Q : TriadicCube d) (c : Vertex d) :
    sourceThreeQuarter Q c = (↑(Q.threeQuarterCube.shift c).vertices : Set (Vertex d)) := by
  have heven : ((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ) % 2 = 0 := by
    exact_mod_cast rounded_three_quarter_even Q.scale
  have hdiv := Int.emod_add_mul_ediv ((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ) 2
  ext x
  rw [Finset.mem_coe, IntegerCube.mem_vertices]
  simp only [sourceThreeQuarter, Set.mem_setOf_eq, IntegerCube.shift,
    TriadicCube.threeQuarterCube, Pi.add_apply]
  constructor <;> intro h i <;> specialize h i <;> omega

/-- At the original center the source selection equals the existing selection. -/
theorem sourceThreeQuarter_zero (Q : TriadicCube d) :
    sourceThreeQuarter Q 0 = (↑Q.threeQuarterCube.vertices : Set (Vertex d)) := by
  rw [sourceThreeQuarter_eq]
  simp only [IntegerCube.shift, add_zero]

/-- In dimension one and scale one, interpreting the same marked point as the
lower corner instead of the geometric center gives a different lattice set. -/
theorem lower_corner_convention_disagrees :
    (fun _ : Fin 1 => (1 : ℤ)) ∈ (⟨0, 2⟩ : IntegerCube 1).vertices ∧
      (fun _ : Fin 1 => (1 : ℤ)) ∉
        sourceThreeQuarter (⟨1, 0⟩ : TriadicCube 1) 0 := by
  constructor
  · rw [IntegerCube.mem_vertices]
    intro i
    norm_num
  · intro hx
    have h := hx (0 : Fin 1)
    norm_num [sourceThreeQuarter, TriadicCube.center, TriadicCube.side] at h

/-- The centered triple and all of its children have the stated translated
three-quarter selections, including when the triple is not on the original grid. -/
theorem centeredTriple_sourceThreeQuarter (k : ℕ) (y : Vertex d) :
    let Q : TriadicCube d := ⟨k + 1, 0⟩
    sourceThreeQuarter Q (center k y) =
        (↑(Q.threeQuarterCube.shift (center k y)).vertices : Set (Vertex d)) ∧
      ∀ digits, sourceThreeQuarter (Q.child digits) (center k y) =
        (↑((Q.child digits).threeQuarterCube.shift (center k y)).vertices :
          Set (Vertex d)) := by
  constructor
  · exact sourceThreeQuarter_eq _ _
  · intro digits
    exact sourceThreeQuarter_eq _ _

/-- Replacing the selecting set preserves the family of test cubes. -/
theorem sourceThreeQuarter_testCubes (Q : TriadicCube d) :
    Q.testCubes (sourceThreeQuarter Q 0) = Q.testCubes Q.threeQuarterCube.vertices := by
  rw [sourceThreeQuarter_zero]

/-- With the other carriers fixed, the crossing and selected-path predicates agree. -/
theorem sourceThreeQuarter_wellConnectedIn (Q : TriadicCube d) (ω : Configuration d) :
    Q.wellConnectedIn (sourceThreeQuarter Q 0) ω ↔
      Q.wellConnectedIn Q.threeQuarterCube.vertices ω := by
  rw [sourceThreeQuarter_zero]

/-- The source selections work simultaneously for the origin triple and its children. -/
theorem centeredTripleGood_iff_source (ω : Configuration d) (k : ℕ) (y : Vertex d) :
    centeredTripleGood ω k y ↔
      let Q : TriadicCube d := ⟨k + 1, 0⟩
      let ω₀ := configurationTranslation (-center k y) ω
      Q.wellConnectedIn (sourceThreeQuarter Q 0) ω₀ ∧
        ∀ digits, (Q.child digits).wellConnectedIn
          (sourceThreeQuarter (Q.child digits) 0) ω₀ := by
  simp only [centeredTripleGood_iff, sourceThreeQuarter_wellConnectedIn]

end Rigidity.Proofs.Cluster
