import PercolationClusterHomogenization.Proofs.Conductance.CubeLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuDirichlet
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuNuComparison
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuLowerBound

/-!
# Comparison of `μ` and `ν` on triadic cubes of `ℤ^d` with conductances

The weighted analogue of `Proofs/Percolation/GeneralDim/CubeMuNuComparison.lean` and of
`CubeMuLowerBound.lean`. For a resolved triadic cube `U` of side `L` on the partition event and
slopes `p, q`, let `u` be the minimizer of `μ(U, q)` and `v` the maximizer of `ν(U, p)`, affine at
the boundary vertices of the cluster (`exists_envCubeNu_maximizer_affine`). The comparison identity
`|U| ν(U, p) - |U| μ(U, q) - ℓ_q(v) = B_a(v - u, v - u) / 2` (`envCubeNu_sub_envCubeMu_eq`,
AD18.tex (4.8)) and the control of the coarse pairing of `v` (Lemma 4.5, `CubeNablaAffine`), which
do not depend on the conductances, give

`|ν(U, p) - μ(U, q) - q · p - B_a(v - u, v - u) / (2 |U|)| ≤ |q · p| / L + |q|₁ E_p(v) / |U|`

(Corollary 4.6, (4.29), deterministic form), with the boundary error `E_p(v)` of
`CubeNablaAffine`. The conductances enter only through the upper bound `ν ≤ d |p|₁²`
(`envCubeNu_le`, instead of `3^d / 4 |p|₁²` with unit conductances), so that the choice of the
slope `t q` in the comparison gives `μ(U, q) ≤ -|q|² / (4 d²)` up to the boundary errors, with
`t = 1 / (2 d²)` (Armstrong and Dario, Lemma 4.7, (4.30)).
-/

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Comparison of `μ` and `ν`** (Armstrong and Dario, Corollary 4.6, (4.29), deterministic
form, with conductances). The statement of the unit-conductance theorem with the weighted
objects; no constant changes. -/
theorem exists_abs_envCubeNu_sub_envCubeMu_sub_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p q : Fin d → ℝ) :
    ∃ u ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w u =
          cubeCoarsePairing (openEdges a) U q w) ∧
      ∃ v ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w v =
          envFlux a (crossingClusterVertices (openEdges a) U) p w) ∧
      |envCubeNu a U p - envCubeMu a U q - ∑ i, q i * p i -
          envForm a (crossingClusterVertices (openEdges a) U) (v - u) (v - u) / 2 /
            U.latticeVolume| ≤
        |∑ i, q i * p i| / (U.toIntegerCube.size : ℝ) +
          (∑ i, |q i|) * cubeBoundaryError (openEdges a) U p v / U.latticeVolume := by
  obtain ⟨u, hu, hvar_u, -⟩ := exists_envCubeMu_minimizer hd hP hU q
  obtain ⟨v, hv, hvar_v, -, c, hc⟩ := exists_envCubeNu_maximizer_affine hd hP hU p
  refine ⟨u, hu, hvar_u, v, hv, hvar_v, ?_⟩
  have hid := envCubeNu_sub_envCubeMu_eq hd hP hU p q hu hvar_u hv hvar_v
  have hb := abs_cubeCoarsePairing_sub_le hd hP hU p q hc
  have hvol := U.latticeVolume_pos
  set L : ℝ := (U.toIntegerCube.size : ℝ) with hL
  have hL0 : 0 < L := by
    rw [hL, U.cast_size_toIntegerCube]
    positivity
  have hLvol : L ^ (d - 1) * L = U.latticeVolume := by
    rw [U.latticeVolume_eq_size_pow, ← hL, ← pow_succ, Nat.sub_add_cancel hd]
  set s := ∑ i, q i * p i
  set E := (∑ i, |q i|) * cubeBoundaryError (openEdges a) U p v
  set B := envForm a (crossingClusterVertices (openEdges a) U) (v - u) (v - u)
  have key : envCubeNu a U p - envCubeMu a U q - s - B / 2 / U.latticeVolume =
      ((cubeCoarsePairing (openEdges a) U q v - s * (L ^ (d - 1) * (L - 1))) -
        s * L ^ (d - 1)) / U.latticeVolume := by
    rw [eq_div_iff hvol.ne']
    rw [← hLvol] at hid ⊢
    have hB : B / 2 / (L ^ (d - 1) * L) * (L ^ (d - 1) * L) = B / 2 :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [hB]
  rw [key, abs_div, abs_of_pos hvol]
  have hLd : 0 < L ^ (d - 1) := by positivity
  have h1 : |cubeCoarsePairing (openEdges a) U q v - s * (L ^ (d - 1) * (L - 1)) -
        s * L ^ (d - 1)| ≤ E + |s| * L ^ (d - 1) := by
    calc |cubeCoarsePairing (openEdges a) U q v - s * (L ^ (d - 1) * (L - 1)) -
          s * L ^ (d - 1)|
        ≤ |cubeCoarsePairing (openEdges a) U q v - s * (L ^ (d - 1) * (L - 1))| +
            |s * L ^ (d - 1)| := abs_sub _ _
      _ ≤ E + |s| * L ^ (d - 1) := by rw [abs_mul, abs_of_pos hLd]; linarith
  have e : |s| / L + E / U.latticeVolume = (E + |s| * L ^ (d - 1)) / U.latticeVolume := by
    rw [← hLvol]
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right h1 hvol.le

/-- **Ordering of `μ` and `ν`** (Armstrong and Dario, Corollary 4.6, deterministic form, with
conductances): `μ(U, q) ≤ ν(U, p) - q · p` up to the boundary errors. No constant changes. -/
theorem exists_envCubeMu_le_envCubeNu_sub (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p q : Fin d → ℝ) :
    ∃ v ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w v =
          envFlux a (crossingClusterVertices (openEdges a) U) p w) ∧
      envCubeMu a U q ≤ envCubeNu a U p - ∑ i, q i * p i +
        (|∑ i, q i * p i| / (U.toIntegerCube.size : ℝ) +
          (∑ i, |q i|) * cubeBoundaryError (openEdges a) U p v / U.latticeVolume) := by
  obtain ⟨u, -, -, v, hv, hvar_v, h⟩ := exists_abs_envCubeNu_sub_envCubeMu_sub_le hd hP hU p q
  refine ⟨v, hv, hvar_v, ?_⟩
  have hpos : 0 ≤ envForm a (crossingClusterVertices (openEdges a) U) (v - u) (v - u) / 2 /
      U.latticeVolume :=
    div_nonneg (div_nonneg (envForm_self_nonneg _ _ _) (by norm_num)) U.latticeVolume_pos.le
  have := neg_abs_le (envCubeNu a U p - envCubeMu a U q - ∑ i, q i * p i -
    envForm a (crossingClusterVertices (openEdges a) U) (v - u) (v - u) / 2 /
      U.latticeVolume)
  linarith

/-- **Lower bound for `-μ`** (Armstrong and Dario, Lemma 4.7, (4.30), deterministic form, with
conductances). The weighted bound `ν ≤ d |p|₁²` (`envCubeNu_le`) replaces the unit bound
`3^d / 4 |p|₁²`, so the slope is `t q` with `t = 1 / (2 d²)` instead of `2 / (3^d d)`, and the
conclusion `μ(U, q) ≤ -|q|² / (4 d²) + ⋯` replaces `μ(U, q) ≤ -|q|² / (3^d d) + ⋯`. -/
theorem exists_envCubeMu_le_neg_sum_sq (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    ∃ v ∈ envCubeHarmonic a U, (∀ w ∈ envCubeHarmonic a U,
        envForm a (crossingClusterVertices (openEdges a) U) w v =
          envFlux a (crossingClusterVertices (openEdges a) U) ((1 / (2 * d ^ 2) : ℝ) • q) w) ∧
      envCubeMu a U q ≤ -(∑ i, q i ^ 2) / (4 * d ^ 2) +
        (1 / (2 * d ^ 2) * (∑ i, q i ^ 2) / (U.toIntegerCube.size : ℝ) +
          (∑ i, |q i|) * cubeBoundaryError (openEdges a) U ((1 / (2 * d ^ 2) : ℝ) • q) v /
            U.latticeVolume) := by
  set t : ℝ := 1 / (2 * d ^ 2) with ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨v, hv, hvar, hle⟩ := exists_envCubeMu_le_envCubeNu_sub hd hP hU (t • q) q
  refine ⟨v, hv, hvar, ?_⟩
  set S := ∑ i, q i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs : ∑ i, q i * (t • q) i = t * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hs, abs_of_nonneg (by positivity : 0 ≤ t * S)] at hle
  have hν := envCubeNu_le a U (t • q)
  have hp : (∑ i, |(t • q) i|) ^ 2 = t ^ 2 * (∑ i, |q i|) ^ 2 := by
    have : ∑ i, |(t • q) i| = t * ∑ i, |q i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
    rw [this]
    ring
  rw [hp] at hν
  have hq := sq_sum_abs_le_mul_sum_sq q
  rw [← hS] at hq
  have hν' : envCubeNu a U (t • q) ≤ d * t ^ 2 * (d * S) := by
    calc envCubeNu a U (t • q) ≤ d * (t ^ 2 * (∑ i, |q i|) ^ 2) := hν
      _ ≤ d * (t ^ 2 * (d * S)) := by gcongr
      _ = d * t ^ 2 * (d * S) := by ring
  have hval : d * t ^ 2 * (d * S) - t * S = -S / (4 * d ^ 2) := by
    have hd'' : (d : ℝ) ≠ 0 := hd'.ne'
    rw [ht]
    field_simp
    ring
  have hfinal : envCubeNu a U (t • q) - t * S ≤ -S / (4 * d ^ 2) := by linarith
  linarith

end Rigidity.Conductance
