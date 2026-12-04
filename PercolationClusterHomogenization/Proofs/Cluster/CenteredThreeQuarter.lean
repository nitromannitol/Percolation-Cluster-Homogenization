import PercolationClusterHomogenization.Proofs.Cluster.CenteredTripleGood

/-!
# Rounded centered three-quarter cubes

For the convention centered at the geometric center, the rounded half-open
three-quarter cube selects the same tests as the integer cube. The literal
lower-corner reading of the dilation gives a different cube.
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
def roundedCenteredThreeQuarter (Q : TriadicCube d) (c : Vertex d) : Set (Vertex d) :=
  {x | ∀ i, -((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ) ≤ 2 * (x i - (Q.center i + c i)) ∧
    2 * (x i - (Q.center i + c i)) < ((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ)}

/-- The rounded geometrically centered cube is the translated integer three-quarter cube. -/
theorem roundedCenteredThreeQuarter_eq (Q : TriadicCube d) (c : Vertex d) :
    roundedCenteredThreeQuarter Q c = (↑(Q.threeQuarterCube.shift c).vertices : Set (Vertex d)) := by
  have heven : ((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ) % 2 = 0 := by
    exact_mod_cast rounded_three_quarter_even Q.scale
  have hdiv := Int.emod_add_mul_ediv ((3 * 3 ^ Q.scale / 4 : ℕ) : ℤ) 2
  ext x
  rw [Finset.mem_coe, IntegerCube.mem_vertices]
  simp only [roundedCenteredThreeQuarter, Set.mem_setOf_eq, IntegerCube.shift,
    TriadicCube.threeQuarterCube, Pi.add_apply]
  constructor <;> intro h i <;> specialize h i <;> omega

/-- At the original center the rounded centered selection equals the existing selection. -/
theorem roundedCenteredThreeQuarter_zero (Q : TriadicCube d) :
    roundedCenteredThreeQuarter Q 0 = (↑Q.threeQuarterCube.vertices : Set (Vertex d)) := by
  rw [roundedCenteredThreeQuarter_eq]
  simp only [IntegerCube.shift, add_zero]

/-- In dimension one and scale one, interpreting the same marked point as the
lower corner instead of the geometric center gives a different lattice set. -/
theorem lower_corner_convention_disagrees :
    (fun _ : Fin 1 => (1 : ℤ)) ∈ (⟨0, 2⟩ : IntegerCube 1).vertices ∧
      (fun _ : Fin 1 => (1 : ℤ)) ∉
        roundedCenteredThreeQuarter (⟨1, 0⟩ : TriadicCube 1) 0 := by
  constructor
  · rw [IntegerCube.mem_vertices]
    intro i
    norm_num
  · intro hx
    have h := hx (0 : Fin 1)
    norm_num [roundedCenteredThreeQuarter, TriadicCube.center, TriadicCube.side] at h

/-- At scale two the singleton at `(-4, 0)` is selected by the literal
lower-corner three-quarter cube, but not by the centered selection. -/
theorem lower_corner_testCube_disagrees :
    let Q : TriadicCube 2 := ⟨2, 0⟩
    let x : Vertex 2 := fun i => if i = 0 then -4 else 0
    let R : IntegerCube 2 := ⟨x, 1⟩
    R ∈ Q.testCubes (↑(⟨Q.toIntegerCube.corner, 3 * 3 ^ Q.scale / 4⟩ :
      IntegerCube 2).vertices) ∧
      R ∉ Q.testCubes (roundedCenteredThreeQuarter Q 0) := by
  dsimp only
  constructor
  · refine ⟨by norm_num [TriadicCube.side], by norm_num [TriadicCube.side], ?_⟩
    refine ⟨(fun i => if i = 0 then -4 else 0), ?_, ?_⟩
    · rw [IntegerCube.mem_vertices]
      intro i
      fin_cases i <;> norm_num
    · rw [Finset.mem_coe, IntegerCube.mem_vertices]
      intro i
      fin_cases i <;> norm_num [TriadicCube.toIntegerCube, TriadicCube.side]
  · rintro ⟨_, _, x, hx, hcenter⟩
    rw [IntegerCube.mem_vertices] at hx
    have h₁ := hx (0 : Fin 2)
    have h₂ := hcenter (0 : Fin 2)
    norm_num [roundedCenteredThreeQuarter, TriadicCube.center, TriadicCube.side] at h₁ h₂
    omega

/-- For the scale-one origin cube, the literal lower-corner triple excludes a
point of the geometric-center triple. -/
theorem lower_corner_triple_disagrees :
    let Q : TriadicCube 1 := ⟨1, 0⟩
    (fun _ : Fin 1 => (-4 : ℤ)) ∈ (enlSquare 1 (0 : Vertex 1)).vertices ∧
      (fun _ : Fin 1 => (-4 : ℤ)) ∉
        (⟨Q.toIntegerCube.corner, 3 * Q.toIntegerCube.size⟩ : IntegerCube 1).vertices := by
  dsimp only
  constructor
  · rw [IntegerCube.mem_vertices]
    intro i
    norm_num [enlSquare, center, idx, halfSide]
  · rw [IntegerCube.mem_vertices]
    intro h
    have h := h (0 : Fin 1)
    norm_num [TriadicCube.toIntegerCube, TriadicCube.side] at h

/-- The centered triple and all of its children have the stated translated
three-quarter selections, including when the triple is not on the original grid. -/
theorem centeredTriple_roundedCenteredThreeQuarter (k : ℕ) (y : Vertex d) :
    let Q : TriadicCube d := ⟨k + 1, 0⟩
    roundedCenteredThreeQuarter Q (center k y) =
        (↑(Q.threeQuarterCube.shift (center k y)).vertices : Set (Vertex d)) ∧
      ∀ digits, roundedCenteredThreeQuarter (Q.child digits) (center k y) =
        (↑((Q.child digits).threeQuarterCube.shift (center k y)).vertices :
          Set (Vertex d)) := by
  constructor
  · exact roundedCenteredThreeQuarter_eq _ _
  · intro digits
    exact roundedCenteredThreeQuarter_eq _ _

/-- Replacing the selecting set preserves the family of test cubes. -/
theorem roundedCenteredThreeQuarter_testCubes (Q : TriadicCube d) :
    Q.testCubes (roundedCenteredThreeQuarter Q 0) = Q.testCubes Q.threeQuarterCube.vertices := by
  rw [roundedCenteredThreeQuarter_zero]

/-- With the other carriers fixed, the crossing and selected-path predicates agree. -/
theorem roundedCenteredThreeQuarter_wellConnectedIn (Q : TriadicCube d) (ω : Configuration d) :
    Q.wellConnectedIn (roundedCenteredThreeQuarter Q 0) ω ↔
      Q.wellConnectedIn Q.threeQuarterCube.vertices ω := by
  rw [roundedCenteredThreeQuarter_zero]

/-- The rounded centered selections work simultaneously for the origin triple and its children. -/
theorem centeredTripleGood_iff_roundedCentered (ω : Configuration d) (k : ℕ) (y : Vertex d) :
    centeredTripleGood ω k y ↔
      let Q : TriadicCube d := ⟨k + 1, 0⟩
      let ω₀ := configurationTranslation (-center k y) ω
      Q.wellConnectedIn (roundedCenteredThreeQuarter Q 0) ω₀ ∧
        ∀ digits, (Q.child digits).wellConnectedIn
          (roundedCenteredThreeQuarter (Q.child digits) 0) ω₀ := by
  simp only [centeredTripleGood_iff, roundedCenteredThreeQuarter_wellConnectedIn]

end Rigidity.Proofs.Cluster
