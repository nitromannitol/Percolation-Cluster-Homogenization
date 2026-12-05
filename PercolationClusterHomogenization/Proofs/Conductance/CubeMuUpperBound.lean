import PercolationClusterHomogenization.Proofs.Conductance.CubeVariations
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuUpperBound

/-!
# Upper bound for `-μ` on triadic cubes of `ℤ^d` with conductances

The weighted analogue of `Proofs/Percolation/GeneralDim/CubeMuUpperBound.lean`. The coarse pairing
`ℓ_q w` is the unweighted one, so its bound in terms of the lattice gradients of the coarsening and
of the open gradient on the cluster (`abs_cubeCoarsePairing_le_sum_gradNormIn`, Lemma 3.3 of
Armstrong and Dario with `s = 1`) is reused as it is. The only change is the energy: the weights
are at least `λ` on occupied edges (`lam_le_edgeConductance`), so
`λ ∑_{z ∈ C_*(U)} |∇w 1_{a≠0}|(z)² ≤ B_a(w, w)` (`lam_mul_sum_gradNormIn_sq_le_envForm`), the
unit identity `∑ |∇w 1_{a≠0}|² = B(w, w)` becoming an inequality. With Cauchy–Schwarz and Young's
inequality, on the partition event and for a resolved cube,

`-μ(U, q) ≤ d C₃² λ⁻¹ |q|₁² |U|⁻¹ ∑_{z ∈ C_*(U)} size(□_𝒫(z))^{2d-2}`

(`neg_envCubeMu_le`; Armstrong and Dario, Lemma 4.4, (4.12), with the factor `λ⁻¹` from the
ellipticity), and the energy of the minimizer is `-2 |U| μ(U, q)`, which gives the weighted form of
(4.19)–(4.20) (`envForm_envCubeMu_minimizer_le`).
-/

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted energy dominates `λ` times the unweighted energy of the open graph. -/
theorem lam_mul_cubeForm_le_envForm (a : Environment d lam) (U : TriadicCube d)
    (w : CubeFun (openEdges a) U) :
    (lam : ℝ) * cubeForm (openEdges a) U w w ≤
      envForm a (crossingClusterVertices (openEdges a) U) w w := by
  rw [cubeForm_apply, envForm_apply]
  have hpt : ∀ x y : ↥(crossingClusterVertices (openEdges a) U),
      (lam : ℝ) * cubeFormTerm (openEdges a) w w x y ≤
        (w x - w y) * edgeConductance a x.1 y.1 * (w x - w y) := by
    intro x y
    unfold cubeFormTerm
    split_ifs with hadj
    · have hc := lam_le_edgeConductance a hadj
      linarith [mul_nonneg (sq_nonneg (w x - w y)) (sub_nonneg.2 hc)]
    · have h0 := (edgeConductance_mem_Icc a x.1 y.1).1
      rw [mul_zero]
      linarith [mul_nonneg (sq_nonneg (w x - w y)) h0]
  have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
  simp only [← Finset.mul_sum] at h
  linarith

/-- **The weighted energy controls the open gradient.** On the crossing cluster of `U`,
`λ ∑_z |∇w 1_{a≠0}|(z)² ≤ B_a(w, w)` (the weights are at least `λ` on occupied edges). -/
theorem lam_mul_sum_gradNormIn_sq_le_envForm (a : Environment d lam) {U : TriadicCube d}
    (w : CubeFun (openEdges a) U) :
    (lam : ℝ) * ∑ z ∈ crossingClusterVertices (openEdges a) U,
        gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) U)
          (cubeExtend (openEdges a) U w) z ^ 2 ≤
      envForm a (crossingClusterVertices (openEdges a) U) w w := by
  rw [sum_gradNormIn_sq_eq_cubeForm w]
  exact lam_mul_cubeForm_le_envForm a U w

/-- **Coarse pairing and weighted energy** (Armstrong and Dario, proof of Lemma 4.4, (4.14)): on
the partition event and for a resolved cube,
`ℓ_q(w)² ≤ 2d C₃² λ⁻¹ |q|₁² (∑_{z ∈ C_*(U)} size(□_𝒫(z))^{2d-2}) B_a(w, w)`. -/
theorem sq_cubeCoarsePairing_le_envForm (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) (w : CubeFun (openEdges a) U) :
    cubeCoarsePairing (openEdges a) U q w ^ 2 ≤
      2 * d * coarseGradConstant d ^ 2 * (∑ i, |q i|) ^ 2 *
        (∑ z ∈ crossingClusterVertices (openEdges a) U,
          ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1))) *
          ((lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) U) w w) := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  set f := cubeExtend (openEdges a) U w
  set G : Vertex d → ℝ := fun x =>
    gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
      (cubeCoarsen (openEdges a) U w) x
  set g : Vertex d → ℝ := fun z =>
    gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) U) f z
  set m : Vertex d → ℝ := fun z => ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (d - 1)
  have hL := partition_sum_gradNormIn_coarseAnchor_rpow_le hd hP hU f (le_refl (1 : ℝ))
  have hexp : (1 : ℝ) * d - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  simp only [Real.rpow_one, hexp, Real.rpow_natCast] at hL
  have hL' : ∑ x ∈ U.toIntegerCube.vertices, G x ≤
      coarseGradConstant d * ∑ z ∈ crossingClusterVertices (openEdges a) U, m z * g z := hL
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (crossingClusterVertices (openEdges a) U) m g
  have hg2 : ∑ z ∈ crossingClusterVertices (openEdges a) U, g z ^ 2 ≤
      (lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) U) w w := by
    have h := lam_mul_sum_gradNormIn_sq_le_envForm a w
    rw [← div_eq_inv_mul, le_div_iff₀ hlam]
    linarith
  have hm2 : ∑ z ∈ crossingClusterVertices (openEdges a) U, m z ^ 2 =
      ∑ z ∈ crossingClusterVertices (openEdges a) U,
        ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) :=
    Finset.sum_congr rfl fun z _ => by simp only [m]; rw [← pow_mul, mul_comm (d - 1) 2]
  have hG0 : 0 ≤ ∑ x ∈ U.toIntegerCube.vertices, G x :=
    Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  have hmg0 : 0 ≤ ∑ z ∈ crossingClusterVertices (openEdges a) U, m z * g z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (gradNormIn_nonneg _ _ _ _)
  have hC := coarseGradConstant_nonneg d
  have hpair := abs_cubeCoarsePairing_le_sum_gradNormIn (ω := openEdges a) q w
  have hq0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : √(2 * (d : ℝ)) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have h1 : |cubeCoarsePairing (openEdges a) U q w| ≤ (∑ i, |q i|) * √(2 * (d : ℝ)) *
      (coarseGradConstant d * ∑ z ∈ crossingClusterVertices (openEdges a) U, m z * g z) :=
    hpair.trans (mul_le_mul_of_nonneg_left hL' (by positivity))
  have h2 : cubeCoarsePairing (openEdges a) U q w ^ 2 ≤ ((∑ i, |q i|) * √(2 * (d : ℝ)) *
      (coarseGradConstant d * ∑ z ∈ crossingClusterVertices (openEdges a) U, m z * g z)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hM : 0 ≤ ∑ z ∈ crossingClusterVertices (openEdges a) U, m z ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc cubeCoarsePairing (openEdges a) U q w ^ 2
      ≤ ((∑ i, |q i|) * √(2 * (d : ℝ)) *
          (coarseGradConstant d * ∑ z ∈ crossingClusterVertices (openEdges a) U,
            m z * g z)) ^ 2 := h2
    _ = (∑ i, |q i|) ^ 2 * √(2 * (d : ℝ)) ^ 2 * coarseGradConstant d ^ 2 *
          (∑ z ∈ crossingClusterVertices (openEdges a) U, m z * g z) ^ 2 := by ring
    _ ≤ (∑ i, |q i|) ^ 2 * √(2 * (d : ℝ)) ^ 2 * coarseGradConstant d ^ 2 *
          ((∑ z ∈ crossingClusterVertices (openEdges a) U, m z ^ 2) *
            ∑ z ∈ crossingClusterVertices (openEdges a) U, g z ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (∑ i, |q i|) ^ 2 * √(2 * (d : ℝ)) ^ 2 * coarseGradConstant d ^ 2 *
          ((∑ z ∈ crossingClusterVertices (openEdges a) U, m z ^ 2) *
            ((lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) U) w w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2 hM) (by positivity)
    _ = _ := by rw [hsq, hm2]; ring

/-- **Upper bound for `-μ`** (Armstrong and Dario, Lemma 4.4, (4.12)): on the partition event and
for a resolved cube,
`-μ(U, q) ≤ d C₃² λ⁻¹ |q|₁² |U|⁻¹ ∑_{z ∈ C_*(U)} size(□_𝒫(z))^{2d-2}`. -/
theorem neg_envCubeMu_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    -envCubeMu a U q ≤ d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
      (∑ z ∈ crossingClusterVertices (openEdges a) U,
        ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1))) /
        U.latticeVolume := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨u, hu, hvar, hμ⟩ := exists_envCubeMu_minimizer hd hP hU q
  have hvol := U.latticeVolume_pos
  set K2 := 2 * d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
    (∑ z ∈ crossingClusterVertices (openEdges a) U,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1))) with hK2
  have hK0 : 0 ≤ K2 := by positivity
  have hB := envForm_self_nonneg a (crossingClusterVertices (openEdges a) U) u
  have hsq := sq_cubeCoarsePairing_le_envForm hd hP hU q u
  have hsq' : cubeCoarsePairing (openEdges a) U q u ^ 2 ≤
      K2 * envForm a (crossingClusterVertices (openEdges a) U) u u := by
    refine hsq.trans (le_of_eq ?_)
    rw [hK2]
    ring
  set ℓ := cubeCoarsePairing (openEdges a) U q u
  set B := envForm a (crossingClusterVertices (openEdges a) U) u u
  have hℓ : ℓ ≤ (K2 + B) / 2 := by
    nlinarith [sq_nonneg (K2 - B), sq_nonneg (ℓ - (K2 + B) / 2)]
  rw [hμ, neg_div', div_le_div_iff_of_pos_right hvol]
  have e : d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
      (∑ z ∈ crossingClusterVertices (openEdges a) U,
        ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1))) = K2 / 2 := by
    rw [hK2]
    ring
  rw [e]
  linarith

/-- **Energy of the minimizer of `μ`** (the weighted form of (4.19)–(4.20) of Armstrong and
Dario): on the partition event and for a
resolved cube, `B_a(u, u) / |U| ≤ 2d C₃² λ⁻¹ |q|₁² |U|⁻¹ ∑_{z ∈ C_*(U)} size(□_𝒫(z))^{2d-2}`
at a solution `u ∈ A_*(U)` of the first variation equation. -/
theorem envForm_envCubeMu_minimizer_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) {u : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U q w) :
    envForm a (crossingClusterVertices (openEdges a) U) u u / U.latticeVolume ≤
      2 * d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
        (∑ z ∈ crossingClusterVertices (openEdges a) U,
          ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1))) /
          U.latticeVolume := by
  have h1 := envCubeMu_mul_latticeVolume_eq hd hP hU q hu hvar
  have h2 := neg_envCubeMu_le hd hP hU q
  have hvol := U.latticeVolume_pos
  rw [div_le_div_iff_of_pos_right hvol]
  rw [le_div_iff₀ hvol] at h2
  linarith

end Rigidity.Conductance
