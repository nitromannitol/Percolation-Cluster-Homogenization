import PercolationClusterHomogenization.Proofs.Conductance.MinimalSetBounds
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuSubadditiveError
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuSubadditiveError
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRhoSubadditive

/-!
# Subadditivity of `ρ` on the event of small partition cubes, with conductances

The weighted analogue of the second half of `Proofs/Cluster/GeneralRhoSubadditive.lean`. The
conductance-free part of the unit file (`PartitionSizeLe`, the count of exceptional vertices
`card_filter_exceptionalMajorant_le`, `subcubeExceptionalCount_le`, the elementary error bounds
`subadd_err_mu_le` and `subadd_err_nu_le`) is reused at `ω := openEdges a`. On
`PartitionSizeLe (openEdges a) U ℓ` and for `ℓ ≤ n ≤ scale U`:

* `ρ(V) ≤ d S² d + λ⁻¹ d² K² 3^{2ℓ(d-1)}` for `V ⊆ U` of scale at least `ℓ`
  (`envCubeRho_le_of_sizeLe`);
* `ρ(U) ≤ |𝒮|⁻¹ ∑_{V ∈ 𝒮} ρ(V) + C(ℓ) 3^{-n/2}` for `𝒮` the subcubes of scale `n`
  (`envCubeRho_le_avg_add_of_sizeLe`), display (5.56) of Armstrong and Dario.

Here `S` bounds the `ℓ¹` operator norm of `ā⁻¹` (a hypothesis, no constant is chosen), and the
constant is `envRhoSubaddConst d lam S ℓ`.

Constant changes with respect to the unit file (λ enters only through the weighted inputs): the
unit constant `3^d/4` of `ν` is `d` in `envCubeRho_le_of_sizeLe` (`envCubeNu_le`) and `3^d/2` in
`envRhoSubaddConst` (`envCubeNu_mul_latticeVolume_le_sum_add`); `muSubaddConst d` becomes
`envMuSubaddConst d lam` (a factor `λ⁻²` on its `8 d² C₃²` part); the bound of `-μ` by
the partition sizes gets the factor `λ⁻¹` (`envCubeMuBound`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ} {a : Environment d lam}

/-- A bound `ω(U, q)₊ ≤ B |q|²` for every `q` bounds `ρ(U)` by `B`. -/
theorem envCubeRho_le_of_forall [NeZero d] (h : SourceAssumptions d lam P₀) {U : TriadicCube d}
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ q, max (envCubeOmega h a U q) 0 ≤ B * ∑ i, q i ^ 2) : envCubeRho h a U ≤ B := by
  refine ciSup_le fun q => ?_
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (q i) : (0 : ℝ) ≤ ∑ i, q i ^ 2).eq_or_lt
    with h0 | h0
  · rw [← h0, div_zero]
    exact hB0
  · rw [div_le_iff₀ h0]
    exact hB q

/-- `q · ā⁻¹ q ≥ 0`, since `ā = σ I` with `σ > 0`. -/
theorem sum_mul_inv_envCubeAhom_mulVec_nonneg [NeZero d] (h : SourceAssumptions d lam P₀)
    (q : Fin d → ℝ) : 0 ≤ ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := by
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  have hv : (envCubeAhom h)⁻¹ *ᵥ q = σ⁻¹ • q := by
    rw [hA, inv_smul_one_eq hσ.ne', Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hv]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 := mul_nonneg (inv_nonneg.2 hσ.le) (mul_self_nonneg (q i))
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith [show q i * (σ⁻¹ * q i) = σ⁻¹ * (q i * q i) by ring]

/-- `|ā⁻¹ q|₁² ≤ S² d |q|²` for an `ℓ¹` operator bound `S` of `ā⁻¹`. -/
theorem sq_sum_abs_envCubeAhomInv_mulVec_le [NeZero d] (h : SourceAssumptions d lam P₀) {S : ℝ}
    (hSb : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) (q : Fin d → ℝ) :
    (∑ i, |((envCubeAhom h)⁻¹ *ᵥ q) i|) ^ 2 ≤ S ^ 2 * d * ∑ i, q i ^ 2 := by
  have h1 := hSb q
  have h2 := sq_sum_abs_le_card_mul q
  have h3 : (0 : ℝ) ≤ ∑ i, |((envCubeAhom h)⁻¹ *ᵥ q) i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  calc (∑ i, |((envCubeAhom h)⁻¹ *ᵥ q) i|) ^ 2 ≤ (S * ∑ i, |q i|) ^ 2 :=
        pow_le_pow_left₀ h3 h1 2
    _ = S ^ 2 * (∑ i, |q i|) ^ 2 := by ring
    _ ≤ S ^ 2 * (d * ∑ i, q i ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = S ^ 2 * d * ∑ i, q i ^ 2 := by ring

/-- **`ρ ≤ C₁(ℓ)` on the event of small partition cubes** (Step 1 of the proof of Lemma 5.11 of
Armstrong and Dario), with conductances: for a triadic cube `V ⊆ U` of scale at least `ℓ`,
`ρ(V) ≤ d S² d + λ⁻¹ d² K² 3^{2ℓ(d-1)}`, `K` the constant of Lemma 3.3. The unit constant `3ᵈ/4`
of `ν` becomes `d` (`envCubeNu_le`) and the `μ` part gets the factor `λ⁻¹` of `envCubeMuBound`. -/
theorem envCubeRho_le_of_sizeLe [NeZero d] (h : SourceAssumptions d lam P₀)
    {U V : TriadicCube d} {ℓ : ℕ}
    (hS : PartitionSizeLe (openEdges a) U ℓ) (hVU : V.vertices ⊆ U.vertices)
    (hℓ : ℓ ≤ V.scale) {S : ℝ}
    (hSb : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) :
    envCubeRho h a V ≤ d * S ^ 2 * d +
      (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1))) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hres := hS.resolved hVU hℓ
  have hMB : cubeMuBound (openEdges a) V ≤
      d * d * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) := by
    unfold cubeMuBound
    have hvol := V.latticeVolume_pos
    have hsum : ∑ z ∈ V.toIntegerCube.vertices,
        TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) ≤
        V.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) := by
      calc ∑ z ∈ V.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1))
          ≤ ∑ _z ∈ V.toIntegerCube.vertices, ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) := by
            refine Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (stoppingSize_nonneg _ _) ?_ _
            exact hS.stoppingSize_le ((U.mem_toIntegerCube_vertices z).2
              (hVU ((V.mem_toIntegerCube_vertices z).1 hz)))
        _ = V.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, V.card_toIntegerCube_vertices]
    rw [div_le_iff₀ hvol]
    have hK : 0 ≤ (d : ℝ) * d * coarseGradConstant d ^ 2 := by positivity
    calc (d : ℝ) * d * coarseGradConstant d ^ 2 * ∑ z ∈ V.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1))
        ≤ d * d * coarseGradConstant d ^ 2 * (V.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1))) :=
          mul_le_mul_of_nonneg_left hsum hK
      _ = _ := by ring
  have hlam : 0 < (lam : ℝ) := lam.2.1
  refine envCubeRho_le_of_forall h (by positivity) fun q => ?_
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  refine max_le ?_ (by positivity)
  have hν := envCubeNu_le a V ((envCubeAhom h)⁻¹ *ᵥ q)
  have hξ := sq_sum_abs_envCubeAhomInv_mulVec_le h hSb q
  have hμ := neg_envCubeMu_le_envCubeMuBound_mul hd0 hS.1 hres q
  have hdot := sum_mul_inv_envCubeAhom_mulVec_nonneg h q
  have hμ' : envCubeMuBound a V * ∑ i, q i ^ 2 ≤
      (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1))) *
        ∑ i, q i ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMB (inv_nonneg.2 hlam.le)) hq0
  have hν' := mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  simp only [envCubeOmega, if_pos (And.intro hS.1 hres)]
  linarith

/-- The error constant of the subadditivity of `ρ` on the event of small partition cubes. -/
noncomputable def envRhoSubaddConst (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (S : ℝ) (ℓ : ℕ) : ℝ :=
  d * (envMuSubaddConst d lam * (((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) + ((3 : ℝ) ^ ℓ) ^ (2 * d) *
      (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1))) / 2 +
    3 ^ d / 2 * S ^ 2 * (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1) + 1))

/-- The subadditivity constant for `ρ` is nonnegative. -/
theorem envRhoSubaddConst_nonneg (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) {S : ℝ} (ℓ : ℕ) :
    0 ≤ envRhoSubaddConst d lam S ℓ := by
  have := envMuSubaddConst_nonneg d lam
  unfold envRhoSubaddConst
  positivity

/-- The sum of `ρ` over the vertices of `U`, each counted in its subcube of scale `n`. -/
theorem sum_envCubeRho_triadicCubeAt_eq [NeZero d] (h : SourceAssumptions d lam P₀)
    {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale) :
    ∑ x ∈ U.toIntegerCube.vertices, envCubeRho h a (triadicCubeAt n x) =
      ((3 : ℝ) ^ n) ^ d * ∑ V ∈ U.subcubesAt n, envCubeRho h a V := by
  rw [sum_triadicCubeAt_eq hn (fun V _ => envCubeRho h a V), Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Finset.sum_const, nsmul_eq_mul, V.card_toIntegerCube_vertices]
  change ((3 : ℝ) ^ V.scale) ^ d * _ = _
  rw [TriadicCube.scale_of_mem_subcubesAt hV]

/-- **The subadditivity of `ρ` on the event of small partition cubes** (display (5.56) of the
proof of Lemma 5.11 of Armstrong and Dario, with the errors of (4.32) and (4.33)): for
`ℓ ≤ n ≤ scale U`, `ρ(U) ≤ |𝒮|⁻¹ ∑_{V ∈ 𝒮} ρ(V) + C(ℓ) 3^{-n/2}`, `𝒮` the subcubes of scale `n`
of `U`. -/
theorem envCubeRho_le_avg_add_of_sizeLe [NeZero d] (h : SourceAssumptions d lam P₀)
    {U : TriadicCube d} {ℓ n : ℕ}
    (hS : PartitionSizeLe (openEdges a) U ℓ) (hℓn : ℓ ≤ n) (hn : n ≤ U.scale) {S : ℝ}
    (hSb : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) :
    envCubeRho h a U ≤ ((U.subcubesAt n).card : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n, envCubeRho h a V +
      envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hP := hS.1
  have hU : PartitionResolved (openEdges a) U := hS.resolved subset_rfl (hℓn.trans hn)
  have hVres : ∀ x ∈ U.toIntegerCube.vertices,
      PartitionResolved (openEdges a) (triadicCubeAt n x) :=
    fun x hx => hS.resolved (triadicCubeAt_subset hn ((U.mem_toIntegerCube_vertices x).1 hx))
      (by rw [scale_triadicCubeAt]; exact hℓn)
  have hL0 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hs0 : 0 < √((3 : ℝ) ^ n) := Real.sqrt_pos.2 hL0
  have hss : √((3 : ℝ) ^ n) ^ 2 = (3 : ℝ) ^ n := Real.sq_sqrt hL0.le
  have hvol0 : 0 < U.latticeVolume := U.latticeVolume_pos
  have hNb := card_filter_exceptionalMajorant_le hd0 hS hℓn hn
  rw [← hss] at hNb
  have hpow : ∀ z ∈ U.toIntegerCube.vertices,
      (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ 3 ^ ℓ :=
    fun z hz => by
      rw [← stoppingSize_goodCubes_eq hP z]
      exact hS.stoppingSize_le hz
  have hA : ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) ≤
      U.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) := by
    calc _ ≤ ∑ _z ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) :=
          Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (by positivity) (hpow z hz) _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, U.card_toIntegerCube_vertices]
  have hB : ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
      (if ExceptionalMajorant (openEdges a) n z then 1 else 0) ≤
      ((3 : ℝ) ^ ℓ) ^ (2 * d) *
        ((U.toIntegerCube.vertices.filter (ExceptionalMajorant (openEdges a) n)).card : ℝ) := by
    calc _ ≤ ∑ z ∈ U.toIntegerCube.vertices,
          ((3 : ℝ) ^ ℓ) ^ (2 * d) *
            (if ExceptionalMajorant (openEdges a) n z then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (hpow z hz) _) (by split_ifs <;> norm_num)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.card_filter]
          push_cast
          rfl
  have hB0 : 0 ≤ ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
        (if ExceptionalMajorant (openEdges a) n z then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have hA0 : 0 ≤ ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) :=
    Finset.sum_nonneg fun z _ => by positivity
  have hG := subcubeExceptionalCount_le hP U n
  have hG0 : 0 ≤ subcubeExceptionalCount (openEdges a) U n := Nat.cast_nonneg _
  have hcard : ((U.subcubesAt n).card : ℝ) * ((3 : ℝ) ^ n) ^ d = U.latticeVolume :=
    card_subcubesAt_mul_general U hn
  have hc0 : ((U.subcubesAt n).card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcard
    exact hvol0.ne' hcard.symm
  have hvolR : U.latticeVolume * (((U.subcubesAt n).card : ℝ)⁻¹ *
      ∑ V ∈ U.subcubesAt n, envCubeRho h a V) =
      ((3 : ℝ) ^ n) ^ d * ∑ V ∈ U.subcubesAt n, envCubeRho h a V := by
    rw [← hcard]
    field_simp
  have hR0 : 0 ≤ ((U.subcubesAt n).card : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n, envCubeRho h a V :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun V _ => envCubeRho_nonneg h a V)
  have hmu0 := envMuSubaddConst_nonneg d lam
  have hC0 := envRhoSubaddConst_nonneg d lam (S := S) ℓ
  have ht0 : 0 ≤ 1 / √((3 : ℝ) ^ n) := by positivity
  refine envCubeRho_le_of_forall h (add_nonneg hR0 (mul_nonneg hC0 ht0)) fun q => ?_
  have hQ0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hμ := sum_envCubeMu_subcubes_sub_le hd0 hP hU hn q (by positivity : 0 < 1 / √((3 : ℝ) ^ n))
  rw [Finset.sum_congr rfl fun x hx => if_pos (hVres x hx)] at hμ
  have hν := envCubeNu_mul_latticeVolume_le_sum_add hd0 hP hn ((envCubeAhom h)⁻¹ *ᵥ q) hs0
  have hEμ := subadd_err_mu_le hmu0 (sq_sum_abs_le_card_mul q) (sq_nonneg _) hs0 hA hA0 hB hB0
    (by positivity) hNb
  have hEν := subadd_err_nu_le (by positivity : (0 : ℝ) ≤ 3 ^ d / 2)
    (sq_sum_abs_envCubeAhomInv_mulVec_le h hSb q) (sq_nonneg _) hs0 hG hG0 hvol0.le hNb
  have hωU : envCubeOmega h a U q = envCubeNu a U ((envCubeAhom h)⁻¹ *ᵥ q) + -envCubeMu a U q -
      ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := by
    simp only [envCubeOmega, if_pos (And.intro hP hU)]
  have hωV : ∀ x ∈ U.toIntegerCube.vertices, envCubeOmega h a (triadicCubeAt n x) q =
      envCubeNu a (triadicCubeAt n x) ((envCubeAhom h)⁻¹ *ᵥ q) +
        -envCubeMu a (triadicCubeAt n x) q - ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i :=
    fun x hx => by simp only [envCubeOmega, if_pos (And.intro hP (hVres x hx))]
  have hsumω : ∑ x ∈ U.toIntegerCube.vertices, envCubeOmega h a (triadicCubeAt n x) q ≤
      (∑ i, q i ^ 2) * ∑ x ∈ U.toIntegerCube.vertices, envCubeRho h a (triadicCubeAt n x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ =>
      (envCubeOmega_le_envCubeRho_mul h a _ q).trans_eq (mul_comm _ _)
  rw [Finset.sum_congr rfl hωV, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, U.card_toIntegerCube_vertices,
    sum_envCubeRho_triadicCubeAt_eq h hn, ← hvolR] at hsumω
  have hCdef : envRhoSubaddConst d lam S ℓ = d * (envMuSubaddConst d lam *
      (((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) +
      ((3 : ℝ) ^ ℓ) ^ (2 * d) * (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1))) / 2 +
      3 ^ d / 2 * S ^ 2 * (2 * d * Real.exp 1 * ((3 : ℝ) ^ (ℓ + 1) + 1) + 1)) := rfl
  have key : U.latticeVolume * envCubeOmega h a U q ≤ U.latticeVolume *
      ((((U.subcubesAt n).card : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n, envCubeRho h a V +
        envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n))) * ∑ i, q i ^ 2) := by
    rw [hωU, hCdef]
    linarith
  exact max_le (le_of_mul_le_mul_left key hvol0) (by positivity)

end Rigidity.Conductance
