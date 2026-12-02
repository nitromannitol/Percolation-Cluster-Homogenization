import PercolationClusterHomogenization.Proofs.Partition.Local

/-!
# A narrow test cube around a donor

A well-connected triadic cube has a test cube of one-third its side which
contains the local neighbourhood of a specified donor, clipped to a larger box.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- A test cube of one-third the triadic side covers the clipped neighbourhood
of a donor, stays in the thickened triadic cube, and has every vertex strictly
less than one test-cube side from the donor in each coordinate. -/
theorem TriadicCube.exists_narrow_testCube_near (Q : TriadicCube d) (hs : 3 ≤ Q.scale)
    {x : Vertex d} (hx : x ∈ Q.vertices) (lo hi : Vertex d)
    (hlo : ∀ i, lo i ≤ Q.center i - Q.radius)
    (hhi : ∀ i, Q.center i + Q.radius ≤ hi i) :
    ∃ R ∈ Q.testCubes Q.threeQuarterCube.vertices,
      R.size = 3 ^ (Q.scale - 1) ∧
      (∀ y : Vertex d, (∀ i, |y i - x i| ≤ (Q.side + 9) / 10) →
        (∀ i, lo i ≤ y i ∧ y i ≤ hi i) → y ∈ R.vertices) ∧
      (∀ y ∈ R.vertices, (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧
        y ∈ Q.thickening ((Q.side + 9) / 10)) ∧
      (∀ y ∈ R.vertices, ∀ i, |y i - x i| < (3 : ℤ) ^ (Q.scale - 1)) := by
  classical
  set N : ℕ := 3 ^ Q.scale
  set L : ℕ := 3 ^ (Q.scale - 1)
  have hNdef : N = 3 ^ Q.scale := rfl
  have hN : (N : ℤ) = Q.side := Q.natCast_three_pow_scale
  have hNL : N = 3 * L := by
    dsimp only [N, L]
    calc
      3 ^ Q.scale = 3 ^ ((Q.scale - 1) + 1) := by congr 1; omega
      _ = 3 * 3 ^ (Q.scale - 1) := by rw [pow_succ']
  have hL9 : 9 ≤ L := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (Q.scale - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsr := Q.side_eq_two_mul_radius_add_one
  set ρ : ℤ := (Q.side + 9) / 10 with hρdef
  let c : Vertex d := fun j => if x j ≤ Q.center j then max (x j - ρ) (lo j)
    else min (x j + ρ) (hi j) - (L : ℤ) + 1
  have hc (j : Fin d) : (x j ≤ Q.center j ∧ c j = max (x j - ρ) (lo j)) ∨
      (Q.center j < x j ∧ c j = min (x j + ρ) (hi j) - (L : ℤ) + 1) := by
    by_cases h : x j ≤ Q.center j
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨lt_of_not_ge h, if_neg h⟩
  have hmm (j : Fin d) : x j - ρ ≤ max (x j - ρ) (lo j) ∧ lo j ≤ max (x j - ρ) (lo j) ∧
      (max (x j - ρ) (lo j) = x j - ρ ∨ max (x j - ρ) (lo j) = lo j) ∧
      min (x j + ρ) (hi j) ≤ x j + ρ ∧ min (x j + ρ) (hi j) ≤ hi j ∧
      (min (x j + ρ) (hi j) = x j + ρ ∨ min (x j + ρ) (hi j) = hi j) :=
    ⟨le_max_left _ _, le_max_right _ _, max_choice _ _, min_le_left _ _, min_le_right _ _,
      min_choice _ _⟩
  have hxQ := (Q.mem_vertices_iff_coord x).1 hx
  let R : IntegerCube d := ⟨c, L⟩
  have hmemR (y : Vertex d) : y ∈ R.vertices ↔ ∀ j, c j ≤ y j ∧ y j < c j + L := by
    rw [IntegerCube.mem_vertices]
  have hR : R ∈ Q.testCubes Q.threeQuarterCube.vertices := by
    refine ⟨by change Q.side ≤ 10 * (L : ℤ); omega,
      by change 2 * (L : ℤ) ≤ Q.side; omega, ?_⟩
    set K : ℕ := 3 * 3 ^ Q.scale / 4 with hKdef
    have hK : (K : ℤ) = 3 * Q.side / 4 := by rw [hKdef, ← hNdef]; omega
    refine ⟨fun j => max (c j) (Q.center j - (K : ℤ) / 2), ?_, ?_⟩
    · rw [hmemR]
      intro j
      have := hc j
      have := hmm j
      have := hxQ j
      have := hlo j
      have := hhi j
      refine ⟨le_max_left _ _, max_lt (by omega) (by omega)⟩
    · rw [Finset.mem_coe, IntegerCube.mem_vertices]
      intro j
      have := hc j
      have := hmm j
      have := hxQ j
      have := hlo j
      have := hhi j
      change Q.center j - (K : ℤ) / 2 ≤ max (c j) (Q.center j - (K : ℤ) / 2) ∧
        max (c j) (Q.center j - (K : ℤ) / 2) < Q.center j - (K : ℤ) / 2 + (K : ℤ)
      exact ⟨le_max_right _ _, max_lt (by omega) (by omega)⟩
  have hbox : ∀ y : Vertex d, (∀ i, |y i - x i| ≤ ρ) →
      (∀ i, lo i ≤ y i ∧ y i ≤ hi i) → y ∈ R.vertices := by
    intro y hy hlohi
    rw [hmemR]
    intro j
    have := abs_le.mp (hy j)
    have := hlohi j
    have := hc j
    have := hmm j
    have := hxQ j
    omega
  have hsub : ∀ y ∈ R.vertices, (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧
      y ∈ Q.thickening ρ := by
    intro y hyR
    rw [hmemR] at hyR
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := hyR j
      have := hc j
      have := hmm j
      have := hxQ j
      have := hlo j
      have := hhi j
      omega
    · have := hyR j
      have := hc j
      have := hmm j
      have := hxQ j
      have := hlo j
      have := hhi j
      constructor <;> omega
  have hρ : 0 ≤ ρ := by omega
  have hxR : x ∈ R.vertices := by
    apply hbox
    · intro i
      simpa using hρ
    · intro i
      have := hxQ i
      have := hlo i
      have := hhi i
      omega
  refine ⟨R, hR, rfl, hbox, hsub, ?_⟩
  intro y hy i
  have hy' := (hmemR y).1 hy i
  have hx' := (hmemR x).1 hxR i
  have hcast : (L : ℤ) = (3 : ℤ) ^ (Q.scale - 1) := by simp [L]
  rw [← hcast, abs_lt]
  omega

/-- A well-connected root gives the usual alternative of paths in the
union of the narrow test cube and the original triadic cube. -/
theorem TriadicCube.IsWellConnectedRoot.exists_narrow_testCube_reachable_or
    {ω : Configuration d} {Q : TriadicCube d} {root : Vertex d}
    (hroot : Q.IsWellConnectedRoot ω root) (hs : 3 ≤ Q.scale)
    {x b : Vertex d} (hx : x ∈ Q.vertices) (lo hi : Vertex d)
    (hlo : ∀ i, lo i ≤ Q.center i - Q.radius)
    (hhi : ∀ i, Q.center i + Q.radius ≤ hi i)
    {D : Set (Vertex d)} (hxD : x ∈ D)
    (hD : ∀ y ∈ D, ∀ i, lo i ≤ y i ∧ y i ≤ hi i)
    (hxb : (openIn ω D).Reachable x b) :
    ∃ R ∈ Q.testCubes Q.threeQuarterCube.vertices,
      R.size = 3 ^ (Q.scale - 1) ∧
      (∀ y ∈ R.vertices, (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧
        y ∈ Q.thickening ((Q.side + 9) / 10)) ∧
      (∀ y ∈ R.vertices, ∀ i, |y i - x i| < (3 : ℤ) ^ (Q.scale - 1)) ∧
      ((openIn ω (↑R.vertices ∪ Q.vertices)).Reachable x b ∨
        (openIn ω (↑R.vertices ∪ Q.vertices)).Reachable x root) := by
  obtain ⟨R, hR, hsize, hbox, hsub, hnear⟩ :=
    Q.exists_narrow_testCube_near hs hx lo hi hlo hhi
  have hboxD : ∀ y ∈ D, (∀ i, |y i - x i| ≤ (Q.side + 9) / 10) → y ∈ R.vertices :=
    fun y hy hdist => hbox y hdist (hD y hy)
  have hpath := hroot.reachable_or_of_testCube hR hxD hboxD hxb
  refine ⟨R, hR, hsize, hsub, hnear, ?_⟩
  rcases hpath with hpath | hpath
  · exact Or.inl (reachable_openIn_mono Set.subset_union_left hpath)
  · exact Or.inr hpath

end Rigidity.Percolation
