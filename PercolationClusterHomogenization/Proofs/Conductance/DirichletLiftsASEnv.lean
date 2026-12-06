import PercolationClusterHomogenization.Proofs.Conductance.DirichletMeyersEnv
import PercolationClusterHomogenization.Proofs.Conductance.DiscreteTheoremOneEnv
import PercolationClusterHomogenization.Proofs.Conductance.LocalDirichletPolynomialLiftEnv
import PercolationClusterHomogenization.Proofs.Regularity.DirichletLiftsAS

/-!
# Local polynomial lifts above a minimal scale, with conductances

The weighted version of `Proofs/Regularity/DirichletLiftsAS.lean` for conductances in
`{0} ∪ [λ, 1]`. `exists_envCube_harmonic_lifts` gives harmonic lifts (for the weighted operator,
`envCubeHarmonic a`) of the homogeneous harmonic polynomials on the cubes `□_{J n}` above one random
scale, with the unit proof: the boundary Meyers estimate with a mesoscopic cutoff
(`exists_cubeGradNorm_le_of_dirichletMeyersBoxes_env`, with the factor `λ⁻¹` of `caccioppoli_env`
in its constant), Theorem 1 with the discrete homogenized solution
(`envCanonicalCubeHomogenizationError_holds`, whose scale depends on the law `P₀` through `ā`) and
the lift of a polynomial (`exists_envCube_harmonic_lift_of_dirichlet_bounds`, whose constant
`B = CH * CM + 1 + √P` has `d λ⁻¹` in `P`). The exponents `J, s, δ, Θ` and the constants `K k` are
chosen before the law `P₀` and depend only on `d, λ, 𝔭`; the scale is `O_s(Θ)` for the law of the
environment: it is the maximum, explicit by `IsOs.max_explicit`, of the scale of Theorem 1, of the
conductance-free scale of the boxes of the Meyers estimate (`IsOsBond.comp_openEdges`) and of a
constant, raised to the power `J` (`IsOs.pow`).
-/

namespace Rigidity.Conductance

open MeasureTheory Finset LatticeProb LatticeHC LatticeProb.Percolation MvPolynomial
  Rigidity.Percolation Rigidity.External Rigidity.Dirichlet Rigidity.Proofs.Cluster
  Rigidity.Proofs.Regularity
open Rigidity.Proofs.S2

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Taking an integer power of a nonnegative scale divides its stretched-exponential exponent by
that integer, for any law (the version of `IsOsBond.pow` for `IsOs`). -/
theorem IsOs.pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {s θ : ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hθ : 0 < θ) {J : ℕ} (hJ : 0 < J) (h : IsOs μ X s θ) :
    IsOs μ (fun ω => X ω ^ J) (s / (J : ℝ)) (θ ^ J) := by
  have he (ω : Ω) :
      Real.rpow (Max.max (X ω ^ J / θ ^ J) 0) (s / (J : ℝ)) =
        Real.rpow (Max.max (X ω / θ) 0) s := by
    change (Max.max (X ω ^ J / θ ^ J) 0) ^ (s / (J : ℝ)) =
      (Max.max (X ω / θ) 0) ^ s
    have hY : 0 ≤ X ω / θ := div_nonneg (hX ω) hθ.le
    rw [← div_pow, max_eq_left (pow_nonneg hY _), max_eq_left hY,
      ← Real.rpow_natCast (X ω / θ) J, ← Real.rpow_mul hY]
    congr 1
    have hJ' : (J : ℝ) ≠ 0 := (Nat.cast_pos.2 hJ).ne'
    field_simp
  simpa only [IsOs, he] using h

private theorem inverse_mesoscopic_side_le_env (n J : ℕ) (hJ : 0 < J) {δ : ℝ}
    (hδ : δ ≤ 1 / (2 * (J : ℝ))) :
    ((3 : ℝ) ^ n)⁻¹ ≤ (((3 : ℝ) ^ (J * n)) ^ (-δ)) ^ 2 := by
  let S : ℝ := (3 : ℝ) ^ n
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hJ' : 0 < (J : ℝ) := Nat.cast_pos.2 hJ
  have hE : δ * (2 * (J : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hδ
  have he : (3 : ℝ) ^ (J * n) = S ^ J := by dsimp [S]; rw [← pow_mul, Nat.mul_comm]
  rw [he, ← Real.rpow_natCast S J, ← Real.rpow_mul (by linarith : 0 ≤ S),
    ← Real.rpow_two, ← Real.rpow_mul (by linarith : 0 ≤ S),
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hS (by nlinarith only [hE])

/-- The local Dirichlet problem provides harmonic lifts of homogeneous continuum harmonic
polynomials, for the weighted operator, on a geometric sequence of cubes above one random scale. The
numbers `J, s, δ, Θ` and `K k` do not depend on the law `P₀`; the scale is `O_s(Θ)` for the law of
the environment. -/
theorem exists_envCube_harmonic_lifts [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ (J : ℕ), 4 ≤ J ∧ ∃ s δ Θ : ℝ, 0 < s ∧ 0 < δ ∧ δ < 1 ∧ 0 < Θ ∧
      ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
      ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 1 ≤ X a) ∧
        IsOs (environmentLaw d lam P₀ h.carried) X s Θ ∧
        ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ n : ℕ, 1 ≤ n → X a ≤ (3 : ℝ) ^ (J * n) →
          let m := J * n
          let U : TriadicCube d := ⟨m, 0⟩
          PartitionSizeLe (openEdges a) U n ∧
          ∀ (k : ℕ) (f : MvPolynomial (Fin d) ℝ), f.IsHomogeneous k →
            polynomialLaplacian f = 0 →
            ∃ v : CubeFun (openEdges a) U, v ∈ envCubeHarmonic a U ∧
              clusterCubeL2 (openEdges a) m
                (fun x => cubeExtend (openEdges a) U v x - eval (fun i => (x i : ℝ)) f) ≤
                K k * (1 + ‖continuumScaledCoefficients k f 1‖) *
                  ((3 : ℝ) ^ m) ^ ((k : ℝ) - δ) := by
  have hd0 : 0 < d := by omega
  have hl : (0 : ℝ) < lam := lam.2.1
  obtain ⟨CG, hCG, hBoxes⟩ := GeneralDim.exists_dirichletMeyersBoxes_minimalScale hd hpc
  obtain ⟨q, CM, e, hq, hCM, he, k₀, hMeyers⟩ :=
    exists_cubeGradNorm_le_of_dirichletMeyersBoxes_env hd lam hCG
  obtain ⟨c, -, -, hσc, sH, α, CH, hsH, hα, hCH, hY⟩ :=
    envCanonicalCubeHomogenizationError_holds hd lam hpc (p' := 2 * q) (by linarith)
  obtain ⟨J, hJ⟩ := exists_nat_ge (max ((max 4 (2 * d + 1) : ℕ) : ℝ) (e / (α / 2)))
  have hJnum : max (4 : ℕ) (2 * d + 1) ≤ J := by exact_mod_cast (le_max_left _ _).trans hJ
  have hJ4 : 4 ≤ J := (le_max_left _ _).trans hJnum
  have hJd : 2 * d + 1 ≤ J := (le_max_right _ _).trans hJnum
  have hJ0 : 0 < J := by omega
  have hJR : (0 : ℝ) < J := Nat.cast_pos.2 hJ0
  have hJloss : e ≤ (J : ℝ) * (α / 2) :=
    (div_le_iff₀ (by positivity : 0 < α / 2)).1 ((le_max_right _ _).trans hJ)
  obtain ⟨sZ, θZ, hsZ, hθZ, Z, hZm, _, hZos, hZ⟩ := hBoxes J hJ0
  -- the explicit scales
  have hs₁ : 0 < min sH sZ := lt_min hsH hsZ
  have hθ₁ : 0 < isOsMaxScale sH sZ CH θZ := isOsMaxScale_pos hCH
  let k₁ : ℝ := (3 : ℝ) ^ k₀
  have hk₁ : 1 ≤ k₁ := one_le_pow₀ (by norm_num)
  have hk₁0 : 0 < k₁ := zero_lt_one.trans_le hk₁
  have hθ₂ : 0 < isOsMaxScale (min sH sZ) (min sH sZ) (isOsMaxScale sH sZ CH θZ)
      (k₁ * 3 ^ (1 / min sH sZ)) := isOsMaxScale_pos hθ₁
  let δ := min (α / 2) (1 / (2 * (J : ℝ)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ₁ : δ ≤ 1 / (2 * (J : ℝ)) := min_le_right _ _
  have hδ₂ : δ < 1 := hδ₁.trans_lt (by
    rw [div_lt_one (by positivity)]
    have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast Nat.succ_le_of_lt hJ0
    linarith)
  choose K hK hLift using fun k => exists_envCube_harmonic_lift_of_dirichlet_bounds hd0 lam k
  let P := 2 * ((d : ℝ) ^ 2 + 1) *
    (2 * (d : ℝ) ^ 2 + 8 * 3 ^ d * (d : ℝ) ^ 2 * Real.exp 1 + d * (lam : ℝ)⁻¹)
  let B := CH * CM + 1 + √P
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨J, hJ4, min sH sZ / (J : ℝ), δ,
    (isOsMaxScale (min sH sZ) (min sH sZ) (isOsMaxScale sH sZ CH θZ)
      (k₁ * 3 ^ (1 / min sH sZ))) ^ J,
    by positivity, hδ, hδ₂, by positivity, fun k => K k * B, fun k => mul_pos (hK k) hB, ?_⟩
  intro P₀ h hp
  subst hp
  obtain ⟨σ, hσ, hAσ⟩ := exists_envAhom_eq_smul_one h
  obtain ⟨hcσ, hσc'⟩ := hσc P₀ h rfl σ hAσ
  obtain ⟨Y, hYm, hY0, hYos, hYae⟩ := hY P₀ h rfl σ hcσ hσc' hAσ
  have hZm' : Measurable fun a : Environment d lam => Z (openEdges a) :=
    hZm.comp measurable_openEdges
  have hZos' := IsOsBond.comp_openEdges h.carried hZm hZos
  have hTm : Measurable fun a : Environment d lam => max (Y a) (Z (openEdges a)) :=
    hYm.max hZm'
  have hT := IsOs.max_explicit hsH hsZ hCH hθZ hYm hZm' hYos hZos'
  have hKc := isOs_const (μ := environmentLaw d lam P₀ h.carried) hk₁0 hs₁
  have hX₀os := IsOs.max_explicit hs₁ hs₁ hθ₁ (by positivity) hTm measurable_const hT hKc
  rw [min_self] at hX₀os
  let T (a : Environment d lam) := max (Y a) (Z (openEdges a))
  let X₀ (a : Environment d lam) := max (T a) k₁
  have hX₀ (a : Environment d lam) : 1 ≤ X₀ a := hk₁.trans (le_max_right _ _)
  have hPowOs := IsOs.pow (fun a => (hX₀ a).trans' zero_le_one) hθ₂ hJ0 hX₀os
  refine ⟨fun a => X₀ a ^ J, (hTm.max measurable_const).pow_const _,
    fun a => one_le_pow₀ (hX₀ a), hPowOs, ?_⟩
  filter_upwards [hYae, ae_openEdges h.carried hZ] with a hYa hZa
  intro n hn hXY
  dsimp only
  let m := J * n
  let U : TriadicCube d := ⟨m, 0⟩
  let S : ℝ := (3 : ℝ) ^ n
  let R : ℝ := (3 : ℝ) ^ m
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR₀ := one_pos.trans_le hR
  have hm : n ≤ m := Nat.le_mul_of_pos_left _ hJ0
  have hSm : S ≤ R := pow_le_pow_right₀ (by norm_num) hm
  have heR : R = S ^ J := by dsimp [R, S, m]; rw [← pow_mul, Nat.mul_comm]
  have hXS : X₀ a ≤ S := by
    apply (pow_le_pow_iff_left₀ (zero_le_one.trans (hX₀ a)) (zero_le_one.trans hS) hJ0.ne').1
    simpa only [← heR] using hXY
  have hYS : Y a ≤ S :=
    ((le_max_left (Y a) (Z (openEdges a))).trans (le_max_left (T a) k₁)).trans hXS
  have hZS : Z (openEdges a) ≤ S :=
    ((le_max_right (Y a) (Z (openEdges a))).trans (le_max_left (T a) k₁)).trans hXS
  have hk₀n : k₀ ≤ n := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
    ((le_max_right (T a) k₁).trans hXS)
  obtain ⟨hP, hHres, hHom⟩ := hYa m (hYS.trans hSm)
  have hGeo := hZa.2 n hZS
  have hSize : PartitionSizeLe (openEdges a) U n := by
    refine ⟨hP, fun x hx => ?_⟩
    have hCube : x ∈ cube m (0 : Vertex d) :=
      mem_cube_zero_of_mem_cubeFinset (mem_cubeFinset_iff_vertices.2 hx)
    exact Nat.le_of_succ_le (hGeo.1 x (cube_subset_enl 1 m 0 hCube))
  have hSide : S ^ (2 * d + 1) ≤ R := by rw [heR]; exact pow_le_pow_right₀ hS hJd
  have hLoss : S ^ e * R ^ (-α) ≤ R ^ (-δ) :=
    (mesoscopic_loss_mul_decay_le n J hJloss).trans
      (Real.rpow_le_rpow_of_exponent_le hR
        (by dsimp [δ]; linarith [min_le_left (α / 2) (1 / (2 * (J : ℝ)))]))
  have hInv : R⁻¹ ≤ R ^ (-δ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  refine ⟨hSize, fun k f hf hLap => ?_⟩
  refine hLift k (hn.trans hm) hP hHres hSize hσ hCH.le hCM hSide hLoss
    (inverse_mesoscopic_side_le_env n J hJ0 hδ₁) hInv
    (hMeyers a hP n m hm (hk₀n.trans hm) hHres hGeo) ?_ f hf hLap
  intro v hv
  let u := cubeExtend (openEdges a) U v
  have hvEq : (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x.val) = v :=
    funext fun x => cubeExtend_apply_of_mem v x.2
  have hh := (hHom u (hvEq.symm ▸ hv)).2.2.2
  have e₁ : (3 : ℝ) ^ (-(m : ℝ)) = R⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have e₂ : (3 : ℝ) ^ (-(α * (m : ℝ))) = R ^ (-α) := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [e₁, e₂, ← div_eq_inv_mul] at hh
  have h := (div_le_iff₀ hR₀).1 hh
  refine h.trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hR₀, Real.rpow_one]
  ring

end Rigidity.Conductance
