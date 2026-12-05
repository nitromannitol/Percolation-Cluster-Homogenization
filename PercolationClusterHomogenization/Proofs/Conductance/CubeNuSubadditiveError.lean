import PercolationClusterHomogenization.Proofs.Conductance.CubeSubadditive
import PercolationClusterHomogenization.Proofs.Conductance.CubeLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeVariations
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuSubadditiveError

/-!
# The error in the subadditivity of the weighted `ν` on triadic cubes of `ℤ^d`

The weighted analogue of `Proofs/Percolation/GeneralDim/CubeNuSubadditiveError.lean`. A vertex of
`C_*(U)` that is not exceptional at scale `n` (`IsSubcubeExceptional`, a notion that does not
involve the conductances) has all its open edges inside the cluster of its subcube
(`isResolvedSubcubePair_of_not_isSubcubeExceptional`), so the flux error of the subadditivity of
`ν` (`envCubeNu_le_sum_subcubes`) is carried by the open edges at exceptional vertices. There the
flux term is bounded by `|p|₁ a(x, y) |f(x) − f(y)|`, and the Cauchy–Schwarz inequality with the
bounds `∑ a(x, y)² (f(x) − f(y))² ≤ 2 B_a(f, f)` (the conductances lie in `[0, 1]`) and
`3^d` open edges at a vertex, together with the energy bound `B_a(v, v) = 2 |U| ν(U, p) ≤
2 d |U| |p|₁²`, gives

`|U| ν(U, p) ≤ ∑_{x ∈ U} ν(V(x), p) + (3^d/2) |p|₁² (s G + |U| / s)`

for every `s > 0`, where `G` is the number of exceptional vertices of `C_*(U)` (Armstrong and
Dario, proof of Lemma 4.8, (4.33)). The constant is twice that of the unit-conductance file:
the weighted energy is bounded by `2 |U| ν`, with `ν ≤ d |p|₁²` (`envCubeNu_le`), and
`d ≤ 3^d`; that is, `2B ≤ 4 · 3^d |U| |p|₁²`, which gives `3^d / 2` in place of the unit `3^d / 4`.
-/

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The weighted flux error is carried by the exceptional vertices.** -/
theorem envFlux_error_le (hd : 0 < d) {a : Environment d lam} (hP : PartitionEvent (openEdges a))
    {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale) (p : Fin d → ℝ) (v : CubeFun (openEdges a) U)
    {s : ℝ} (hs : 0 < s)
    (hB : 2 * envForm a (crossingClusterVertices (openEdges a) U) v v ≤
      4 * 3 ^ d * U.latticeVolume * (∑ i, |p i|) ^ 2) :
    (1 / 2 : ℝ) * ∑ x ∈ crossingClusterVertices (openEdges a) U,
        ∑ y ∈ crossingClusterVertices (openEdges a) U,
        (if IsResolvedSubcubePair (openEdges a) n x y then 0 else envFluxTerm a U p v x y) ≤
      3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
        (s * subcubeExceptionalCount (openEdges a) U n + U.latticeVolume / s) := by
  set C := crossingClusterVertices (openEdges a) U
  set f := cubeExtend (openEdges a) U v
  set P := ∑ i, |p i| with hPdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set X := ∑ x ∈ C, ∑ y ∈ C,
    (if IsSubcubeExceptional (openEdges a) n x ∧ (openGraph (openEdges a)).Adj x y then
      edgeConductance a x y * |f x - f y| else 0) with hX
  -- each term not in a resolved pair is at most `P a(x, y) |f x - f y|` at an exceptional vertex
  have hterm : ∀ x ∈ C, ∀ y ∈ C, (if IsResolvedSubcubePair (openEdges a) n x y then 0
      else envFluxTerm a U p v x y) ≤ P * (if IsSubcubeExceptional (openEdges a) n x ∧
        (openGraph (openEdges a)).Adj x y then edgeConductance a x y * |f x - f y| else 0) := by
    intro x hx y _
    by_cases hpair : IsResolvedSubcubePair (openEdges a) n x y
    · rw [if_pos hpair]
      refine mul_nonneg hP0 ?_
      split_ifs
      · exact mul_nonneg (edgeConductance_mem_Icc a x y).1 (abs_nonneg _)
      · exact le_rfl
    · rw [if_neg hpair]
      simp only [envFluxTerm]
      by_cases hxy : (openGraph (openEdges a)).Adj x y
      · have hEx : IsSubcubeExceptional (openEdges a) n x := by
          by_contra hne
          exact hpair (isResolvedSubcubePair_of_not_isSubcubeExceptional hd hP hn hx hxy hne)
        rw [if_pos ⟨hEx, hxy⟩]
        have ha := abs_sum_mul_sub_le_of_adj (ω := openEdges a) (p := p) hxy
        have hc0 := (edgeConductance_mem_Icc a x y).1
        calc (∑ i, p i * ((x i : ℝ) - y i)) * edgeConductance a x y * (f x - f y)
            ≤ |(∑ i, p i * ((x i : ℝ) - y i)) * edgeConductance a x y * (f x - f y)| :=
              le_abs_self _
          _ = |∑ i, p i * ((x i : ℝ) - y i)| * (edgeConductance a x y * |f x - f y|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc0, mul_assoc]
          _ ≤ P * (edgeConductance a x y * |f x - f y|) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc0 (abs_nonneg _))
              have h' : |∑ i, p i * ((x i : ℝ) - y i)| = |∑ i, p i * ((y i : ℝ) - x i)| := by
                rw [← abs_neg, ← Finset.sum_neg_distrib]
                refine congrArg abs (Finset.sum_congr rfl fun i _ => ?_)
                ring
              rw [h']
              exact ha
      · have hc : edgeConductance a x y = 0 := by
          have h0 := edgeConductance_eq_ite_openGraph a x y
          rw [if_neg hxy] at h0
          exact h0
        rw [hc, if_neg (fun h => hxy h.2)]
        simp
  have hsum : ∑ x ∈ C, ∑ y ∈ C, (if IsResolvedSubcubePair (openEdges a) n x y then 0
      else envFluxTerm a U p v x y) ≤ P * X := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => hterm x hx y hy
  -- Cauchy–Schwarz
  set a' : Vertex d × Vertex d → ℝ := fun e =>
    if IsSubcubeExceptional (openEdges a) n e.1 ∧ (openGraph (openEdges a)).Adj e.1 e.2
      then 1 else 0
  set b : Vertex d × Vertex d → ℝ := fun e =>
    if (openGraph (openEdges a)).Adj e.1 e.2 then edgeConductance a e.1 e.2 * |f e.1 - f e.2|
      else 0
  have hXab : X = ∑ e ∈ C ×ˢ C, a' e * b e := by
    rw [hX, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : IsSubcubeExceptional (openEdges a) n x ∧ (openGraph (openEdges a)).Adj x y
    · rw [if_pos h]
      simp only [a', b, if_pos h, if_pos h.2, one_mul]
    · rw [if_neg h]
      simp only [a', b, if_neg h, zero_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (C ×ˢ C) a' b
  have hb2 : ∑ e ∈ C ×ˢ C, b e ^ 2 ≤ 2 * envForm a C v v := by
    rw [envForm_self_eq_sum, Finset.sum_product]
    rw [show (2 : ℝ) * ((1 / 2) * ∑ x ∈ C, ∑ y ∈ C, (f x - f y) * edgeConductance a x y *
        (f x - f y)) = ∑ x ∈ C, ∑ y ∈ C, (f x - f y) * edgeConductance a x y * (f x - f y) by
      ring]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hc := edgeConductance_mem_Icc a x y
    have hnn : 0 ≤ edgeConductance a x y * (f x - f y) ^ 2 :=
      mul_nonneg hc.1 (sq_nonneg _)
    have heq : (f x - f y) * edgeConductance a x y * (f x - f y) =
        edgeConductance a x y * (f x - f y) ^ 2 := by ring
    rw [heq]
    simp only [b]
    split_ifs
    · rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hc.1 hc.2 two_ne_zero) (sq_nonneg _)
    · simpa using hnn
  have ha2 : ∑ e ∈ C ×ˢ C, a' e ^ 2 ≤ 3 ^ d * subcubeExceptionalCount (openEdges a) U n := by
    rw [Finset.sum_product]
    have hrow : ∀ x ∈ C, ∑ y ∈ C, a' (x, y) ^ 2 ≤
        if IsSubcubeExceptional (openEdges a) n x then (3 : ℝ) ^ d else 0 := by
      intro x _
      by_cases hEx : IsSubcubeExceptional (openEdges a) n x
      · rw [if_pos hEx]
        have hcard := card_filter_openGraph_adj_le (ω := openEdges a) C x
        have hcard' : ((C.filter fun y => (openGraph (openEdges a)).Adj x y).card : ℝ) ≤ 3 ^ d := by
          exact_mod_cast hcard
        calc ∑ y ∈ C, a' (x, y) ^ 2 =
            ((C.filter fun y => (openGraph (openEdges a)).Adj x y).card : ℝ) := by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [a', hEx, true_and]
              split_ifs <;> simp
          _ ≤ 3 ^ d := hcard'
      · rw [if_neg hEx]
        refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
        simp only [a', hEx, false_and, if_false]
        norm_num
    calc ∑ x ∈ C, ∑ y ∈ C, a' (x, y) ^ 2 ≤
          ∑ x ∈ C, (if IsSubcubeExceptional (openEdges a) n x then (3 : ℝ) ^ d else 0) :=
          Finset.sum_le_sum hrow
      _ = 3 ^ d * subcubeExceptionalCount (openEdges a) U n := by
          rw [subcubeExceptionalCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
  have hG0 : 0 ≤ subcubeExceptionalCount (openEdges a) U n := Nat.cast_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact mul_nonneg (edgeConductance_mem_Icc a x y).1 (abs_nonneg _)
    · exact le_rfl
  have hsq : X ^ 2 ≤ (3 ^ d * subcubeExceptionalCount (openEdges a) U n) *
      (4 * 3 ^ d * U.latticeVolume * P ^ 2) := by
    rw [hXab]
    calc (∑ e ∈ C ×ˢ C, a' e * b e) ^ 2
        ≤ (∑ e ∈ C ×ˢ C, a' e ^ 2) * ∑ e ∈ C ×ˢ C, b e ^ 2 := hcs
      _ ≤ (3 ^ d * subcubeExceptionalCount (openEdges a) U n) * (2 * envForm a C v v) :=
          mul_le_mul ha2 hb2 (Finset.sum_nonneg fun e _ => sq_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  have hvol := U.latticeVolume_pos
  set G := subcubeExceptionalCount (openEdges a) U n with hGdef
  -- the bound `X ≤ 3^d P (s G + |U| / s)`
  have hR0 : 0 ≤ 3 ^ d * P * (s * G + U.latticeVolume / s) := by positivity
  have hR2 : (3 ^ d * G) * (4 * 3 ^ d * U.latticeVolume * P ^ 2) ≤
      (3 ^ d * P * (s * G + U.latticeVolume / s)) ^ 2 := by
    have e : (3 ^ d * P * (s * G + U.latticeVolume / s)) ^ 2 -
        (3 ^ d * G) * (4 * 3 ^ d * U.latticeVolume * P ^ 2) =
        (3 ^ d * P * (s * G - U.latticeVolume / s)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (3 ^ d * P * (s * G - U.latticeVolume / s))]
  have hXR : X ≤ 3 ^ d * P * (s * G + U.latticeVolume / s) :=
    (pow_le_pow_iff_left₀ hX0 hR0 two_ne_zero).1 (hsq.trans hR2)
  calc (1 / 2 : ℝ) * ∑ x ∈ C, ∑ y ∈ C, (if IsResolvedSubcubePair (openEdges a) n x y then 0
        else envFluxTerm a U p v x y) ≤ (1 / 2) * (P * X) := by gcongr
    _ ≤ (1 / 2) * (P * (3 ^ d * P * (s * G + U.latticeVolume / s))) := by gcongr
    _ = _ := by ring

/-- **Subadditivity of the weighted `ν` with the exceptional vertices** (Armstrong and Dario, proof
of Lemma 4.8, (4.33)). On the partition event, for every `s > 0`,
`|U| ν(U, p) ≤ ∑_{x ∈ U} ν(V(x), p) + (3^d/2) |p|₁² (s G + |U| / s)`, where `G` is the number of
exceptional vertices of `C_*(U)` at scale `n`. -/
theorem envCubeNu_mul_latticeVolume_le_sum_add (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (p : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    envCubeNu a U p * U.latticeVolume ≤
      ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p +
        3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
          (s * subcubeExceptionalCount (openEdges a) U n + U.latticeVolume / s) := by
  obtain ⟨v, hv, hvar, hle⟩ := envCubeNu_le_sum_subcubes hd hP hn p
  have hdrop : ∑ x ∈ U.toIntegerCube.vertices,
      (if PartitionResolved (openEdges a) (triadicCubeAt n x)
        then envCubeNu a (triadicCubeAt n x) p else 0) ≤
      ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p :=
    Finset.sum_le_sum fun x _ => by
      split_ifs
      · exact le_rfl
      · exact envCubeNu_nonneg a _ p
  have hB : 2 * envForm a (crossingClusterVertices (openEdges a) U) v v ≤
      4 * 3 ^ d * U.latticeVolume * (∑ i, |p i|) ^ 2 := by
    have h1 := envCubeNu_mul_latticeVolume_eq a p hv hvar
    have h2 := envCubeNu_le a U p
    have hvol := U.latticeVolume_pos
    have hd3 : (d : ℝ) ≤ 3 ^ d := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    have hP2 : 0 ≤ (∑ i, |p i|) ^ 2 := sq_nonneg _
    have h3 : envCubeNu a U p * U.latticeVolume ≤ d * (∑ i, |p i|) ^ 2 * U.latticeVolume :=
      mul_le_mul_of_nonneg_right h2 hvol.le
    have h4 : (d : ℝ) * (∑ i, |p i|) ^ 2 * U.latticeVolume ≤
        3 ^ d * (∑ i, |p i|) ^ 2 * U.latticeVolume :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd3 hP2) hvol.le
    linarith
  have herr := envFlux_error_le hd hP hn p v hs hB
  linarith

end Rigidity.Conductance
