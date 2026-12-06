import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Conductance.CubeSubadditive
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveError

/-!
# The error in the subadditivity of `μ` on triadic cubes of `ℤ^d` with conductances

The weighted analogue of `Proofs/Cluster/GeneralMuSubadditiveError.lean`. The subadditivity of `μ`
up to the coarse pairing of the minimizer `u` over the exceptional lattice edges
(`sum_envCubeMu_subcubes_le`, AD18.tex Lemma 4.8, (4.32)) is bounded as in the unit-conductance
case: the error is at most `|q|₁ ∑_z |∇u|₁(z) N(z)` (`exceptional_error_le`, which does not depend
on the conductances), where `N(z)` counts the exceptional edges with an endpoint in `□_𝒫(z)`
(`exceptionalEdgeCount_le`). By the Cauchy–Schwarz inequality and Young's inequality with a
parameter `t > 0`, the error is at most

`K |q|₁² (t ∑_{z ∈ U} size(z)^{2d-2} + t⁻¹ ∑_{z ∈ U} size(z)^{2d} 1{z exceptional}) / 2`

(`sum_envCubeMu_subcubes_sub_le`). The conductances change the constant `K` only: the open
gradient is controlled by the weighted energy with the factor `λ⁻¹`
(`lam_mul_cubeForm_le_envForm` with `sum_gradNormIn_sq_eq_cubeForm`), and the energy of the
minimizer carries a second factor `λ⁻¹` (`envForm_envCubeMu_minimizer_le`), so the term
`8 d² C₃²` of the unit constant `muSubaddConst` becomes `8 d² C₃² λ⁻²` in `envMuSubaddConst`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The constant of the subadditivity error of `μ` with conductances: the unit constant
`muSubaddConst d = 8 d² C₃² + d² 9^d` with `8 d² C₃²` replaced by `8 d² C₃² λ⁻²`. -/
noncomputable def envMuSubaddConst (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) : ℝ :=
  8 * (d : ℝ) ^ 2 * coarseGradConstant d ^ 2 * ((lam : ℝ)⁻¹) ^ 2 + (d : ℝ) ^ 2 * 9 ^ d

/-- The subadditivity constant of `μ` is nonnegative. -/
theorem envMuSubaddConst_nonneg (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) :
    0 ≤ envMuSubaddConst d lam := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  unfold envMuSubaddConst
  positivity

/-- The open gradient on the cluster is controlled by the weighted energy with the factor `λ⁻¹`:
`∑_z |[∇u]₁(z)|² ≤ 4 d λ⁻¹ B_a(u, u)`, `|[∇u]₁(z)|` the sum of the open increments of `u` at `z`. -/
theorem sum_vertexVariation_sq_le_envForm (a : Environment d lam) {U : TriadicCube d}
    (u : CubeFun (openEdges a) U) :
    ∑ z ∈ crossingClusterVertices (openEdges a) U,
        vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
          (cubeExtend (openEdges a) U u) z ^ 2 ≤
      4 * d * ((lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) U) u u) := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hcf : cubeForm (openEdges a) U u u ≤
      (lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) U) u u := by
    have h := lam_mul_cubeForm_le_envForm a U u
    calc cubeForm (openEdges a) U u u
        = (lam : ℝ)⁻¹ * ((lam : ℝ) * cubeForm (openEdges a) U u u) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hlam.le)
  have hv2 : ∑ z ∈ crossingClusterVertices (openEdges a) U,
      vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
        (cubeExtend (openEdges a) U u) z ^ 2 ≤ 4 * d * cubeForm (openEdges a) U u u := by
    rw [← sum_gradNormIn_sq_eq_cubeForm u, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := vertexVariation_le_gradNormIn (openEdges a)
      (crossingClusterVertices (openEdges a) U) (cubeExtend (openEdges a) U u) z
    have h0 := vertexVariation_nonneg (openEdges a) (crossingClusterVertices (openEdges a) U)
      (cubeExtend (openEdges a) U u) z
    have hd' : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    calc _ ≤ (2 * √(d : ℝ) * gradNormIn (openGraph (openEdges a))
          (crossingClusterVertices (openEdges a) U) (cubeExtend (openEdges a) U u) z) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = _ := by
          rw [mul_pow, mul_pow, hd']
          ring
  exact hv2.trans (mul_le_mul_of_nonneg_left hcf (by positivity))

/-- The exceptional edge counts have square sum at most `d² 9^d ∑ size^{2d} 1{exceptional}`. -/
theorem sum_exceptionalEdgeCount_sq_le {ω : Configuration d} (hP : PartitionEvent ω)
    (U : TriadicCube d) (n : ℕ) :
    ∑ z ∈ crossingClusterVertices ω U, exceptionalEdgeCount ω U n z ^ 2 ≤
      d ^ 2 * 9 ^ d * ∑ z ∈ U.toIntegerCube.vertices,
        ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (2 * d) *
          (if ExceptionalMajorant ω n z then 1 else 0) := by
  have h9 : (9 : ℝ) ^ d = ((3 : ℝ) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc ∑ z ∈ crossingClusterVertices ω U, exceptionalEdgeCount ω U n z ^ 2
      ≤ ∑ z ∈ U.toIntegerCube.vertices, exceptionalEdgeCount ω U n z ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
    _ ≤ ∑ z ∈ U.toIntegerCube.vertices, d ^ 2 * 9 ^ d *
          (((3 : ℝ) ^ (partitionCube ω z).scale) ^ (2 * d) *
            (if ExceptionalMajorant ω n z then 1 else 0)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h := exceptionalEdgeCount_le hP U n z
        have h0 := exceptionalEdgeCount_nonneg (ω := ω) U n z
        have h2 := pow_le_pow_left₀ h0 h 2
        refine h2.trans (le_of_eq ?_)
        rw [h9]
        split_ifs <;> ring
    _ = _ := by rw [Finset.mul_sum]

/-- The Cauchy–Schwarz and Young step: from `A ≤ (τ V + M / τ) / 2` with `τ = t / Q`, `V` bounded
by the energy and `M` by the exceptional counts, `Q A ≤ K Q² (t S + SF / t) / 2`. -/
theorem mul_le_envMuSubaddConst_mul_of_young_bound (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1)
    {Q S SF t A V M : ℝ} (hQ : 0 < Q)
    (ht : 0 < t) (hS : 0 ≤ S) (hSF : 0 ≤ SF)
    (hY : A ≤ (t / Q * V + M / (t / Q)) / 2)
    (hV : V ≤ 4 * d * ((lam : ℝ)⁻¹ * (2 * d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * Q ^ 2 * S)))
    (hM : M ≤ d ^ 2 * 9 ^ d * SF) :
    Q * A ≤ envMuSubaddConst d lam * Q ^ 2 * (t * S + SF / t) / 2 := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (lam : ℝ)⁻¹ := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; exact inv_nonneg.2 hlam.le
  rw [← hℓ] at hV
  have hτ : 0 < t / Q := div_pos ht hQ
  have h1 : Q * A ≤ Q * ((t / Q *
      (4 * d * (ℓ * (2 * d * coarseGradConstant d ^ 2 * ℓ * Q ^ 2 * S))) +
      (d ^ 2 * 9 ^ d * SF) / (t / Q)) / 2) := by
    refine mul_le_mul_of_nonneg_left (hY.trans ?_) hQ.le
    gcongr
  have hfin : Q * ((t / Q * (4 * d * (ℓ * (2 * d * coarseGradConstant d ^ 2 * ℓ * Q ^ 2 * S))) +
      (d ^ 2 * 9 ^ d * SF) / (t / Q)) / 2) =
      (t * (8 * d ^ 2 * coarseGradConstant d ^ 2 * ℓ ^ 2) * Q ^ 2 * S +
        Q ^ 2 * ((d : ℝ) ^ 2 * 9 ^ d) * SF / t) / 2 := by
    field_simp
    ring
  have hsplit : envMuSubaddConst d lam * Q ^ 2 * (t * S + SF / t) / 2 =
      (t * (8 * d ^ 2 * coarseGradConstant d ^ 2 * ℓ ^ 2) * Q ^ 2 * S +
        Q ^ 2 * ((d : ℝ) ^ 2 * 9 ^ d) * SF / t) / 2 +
      (Q ^ 2 * ((d : ℝ) ^ 2 * 9 ^ d) * (t * S) +
        8 * d ^ 2 * coarseGradConstant d ^ 2 * ℓ ^ 2 * Q ^ 2 * (SF / t)) / 2 := by
    rw [envMuSubaddConst, ← hℓ]
    ring
  have hextra : 0 ≤ (Q ^ 2 * ((d : ℝ) ^ 2 * 9 ^ d) * (t * S) +
      8 * d ^ 2 * coarseGradConstant d ^ 2 * ℓ ^ 2 * Q ^ 2 * (SF / t)) / 2 := by positivity
  linarith

/-- **The error in the subadditivity of `μ`** (Armstrong and Dario, Lemma 4.8, (4.32), with the
error over the exceptional edges, with conductances). On the partition event, for a resolved cube
`U`, `n ≤` the scale of `U` and `t > 0`,
`∑_{x ∈ U} 1{V(x) res} μ(V(x), q) - |U| μ(U, q) ≤
  K |q|₁² (t ∑_{z ∈ U} size(z)^{2d-2} + t⁻¹ ∑_{z ∈ U} size(z)^{2d} 1{z exceptional}) / 2`,
with `K = envMuSubaddConst d lam` instead of `muSubaddConst d`. -/
theorem sum_envCubeMu_subcubes_sub_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {n : ℕ} (hn : n ≤ U.scale) (q : Fin d → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∑ x ∈ U.toIntegerCube.vertices,
        (if PartitionResolved (openEdges a) (triadicCubeAt n x)
          then envCubeMu a (triadicCubeAt n x) q else 0) - envCubeMu a U q * U.latticeVolume ≤
      envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * ∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) +
          (∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
              (if ExceptionalMajorant (openEdges a) n z then 1 else 0)) / t) / 2 := by
  obtain ⟨u, hu, hvar, hsub⟩ := sum_envCubeMu_subcubes_le hd hP hU hn q
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 hlam.le
  have hQ0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS0 : 0 ≤ ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hSF0 : 0 ≤ ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
        (if ExceptionalMajorant (openEdges a) n z then 1 else 0) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have herr := exceptional_error_le hd hP hU n q u
  have hvN0 : 0 ≤ ∑ z ∈ crossingClusterVertices (openEdges a) U,
      vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
        (cubeExtend (openEdges a) U u) z * exceptionalEdgeCount (openEdges a) U n z :=
    Finset.sum_nonneg fun z _ =>
      mul_nonneg (vertexVariation_nonneg _ _ _ _) (exceptionalEdgeCount_nonneg _ _ _)
  by_cases hQz : ∑ i, |q i| = 0
  · rw [hQz, zero_mul] at herr
    have h0 : envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * ∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) +
          (∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
              (if ExceptionalMajorant (openEdges a) n z then 1 else 0)) / t) / 2 = 0 := by
      rw [hQz]
      ring
    linarith
  have hQpos : 0 < ∑ i, |q i| := lt_of_le_of_ne hQ0 (Ne.symm hQz)
  have hB : envForm a (crossingClusterVertices (openEdges a) U) u u ≤
      2 * d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
        ∑ z ∈ U.toIntegerCube.vertices,
          ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) := by
    have h := envForm_envCubeMu_minimizer_le hd hP hU q hu hvar
    rw [div_le_div_iff_of_pos_right U.latticeVolume_pos] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity
  have hv2 := sum_vertexVariation_sq_le_envForm a u
  have hN2 := sum_exceptionalEdgeCount_sq_le hP U n
  have hτ : 0 < t / ∑ i, |q i| := div_pos ht hQpos
  have hY : ∑ z ∈ crossingClusterVertices (openEdges a) U,
      vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
        (cubeExtend (openEdges a) U u) z * exceptionalEdgeCount (openEdges a) U n z ≤
      (t / (∑ i, |q i|) * ∑ z ∈ crossingClusterVertices (openEdges a) U,
          vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
            (cubeExtend (openEdges a) U u) z ^ 2 +
        (∑ z ∈ crossingClusterVertices (openEdges a) U,
          exceptionalEdgeCount (openEdges a) U n z ^ 2) / (t / ∑ i, |q i|)) / 2 := by
    have h : ∑ z ∈ crossingClusterVertices (openEdges a) U, 2 *
        (vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
          (cubeExtend (openEdges a) U u) z * exceptionalEdgeCount (openEdges a) U n z) ≤
        ∑ z ∈ crossingClusterVertices (openEdges a) U,
          (t / (∑ i, |q i|) * vertexVariation (openEdges a)
            (crossingClusterVertices (openEdges a) U) (cubeExtend (openEdges a) U u) z ^ 2 +
          exceptionalEdgeCount (openEdges a) U n z ^ 2 / (t / ∑ i, |q i|)) :=
      Finset.sum_le_sum fun z _ => two_mul_mul_le_add_div hτ _ _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h
    linarith
  have hV := hv2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hli)
    (by positivity : (0 : ℝ) ≤ 4 * d))
  have hfin := mul_le_envMuSubaddConst_mul_of_young_bound d lam hQpos ht hS0 hSF0 hY hV hN2
  linarith [hsub, herr, hfin]

end Rigidity.Conductance
