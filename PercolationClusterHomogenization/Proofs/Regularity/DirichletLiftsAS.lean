import PercolationClusterHomogenization.Proofs.Dirichlet.DirichletMeyers
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms
import PercolationClusterHomogenization.Proofs.Dirichlet.DirichletScalePowers
import PercolationClusterHomogenization.Proofs.Regularity.LocalDirichletPolynomialLift

/-!
# Local polynomial lifts above a minimal scale
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory Finset LatticeProb LatticeHC LatticeProb.Percolation MvPolynomial
  Rigidity.Percolation Rigidity.External Rigidity.Dirichlet Rigidity.Proofs.Cluster
open Rigidity.Proofs.S2

variable {d : ℕ}

private theorem inverse_mesoscopic_side_le (n J : ℕ) (hJ : 0 < J) {δ : ℝ}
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

/-- The local Dirichlet problem provides harmonic lifts of homogeneous continuum
harmonic polynomials on a geometric sequence of cubes above one random scale. -/
theorem exists_cube_harmonic_lifts [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ (J : ℕ), 4 ≤ J ∧ ∃ s δ Θ : ℝ, 0 < s ∧ 0 < δ ∧ δ < 1 ∧ 0 < Θ ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s Θ ∧
      ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ n : ℕ, 1 ≤ n → X ω ≤ (3 : ℝ) ^ (J * n) →
          let m := J * n
          let U : TriadicCube d := ⟨m, 0⟩
          PartitionSizeLe ω U n ∧
          ∀ (k : ℕ) (f : MvPolynomial (Fin d) ℝ), f.IsHomogeneous k →
            polynomialLaplacian f = 0 →
            ∃ v : CubeFun ω U, v ∈ cubeHarmonic ω U ∧
              clusterCubeL2 ω m
                (fun x => cubeExtend ω U v x - eval (fun i => (x i : ℝ)) f) ≤
                K k * (1 + ‖continuumScaledCoefficients k f 1‖) *
                  ((3 : ℝ) ^ m) ^ ((k : ℝ) - δ) := by
  have hd0 : 0 < d := by omega
  obtain ⟨CG, hCG, hBoxes⟩ := GeneralDim.exists_dirichletMeyersBoxes_minimalScale hd hpc
  obtain ⟨q, CM, e, hq, hCM, he, k₀, hMeyers⟩ := exists_cubeGradNorm_le_of_dirichletMeyersBoxes hd hCG
  obtain ⟨sH, α, CH, σ, hsH, hα, hCH, hσ, -, Y, hYm, hY0, hYos, hY⟩ :=
    canonicalCubeHomogenizationError_holds hd hpc (p' := 2 * q) (by linarith)
  obtain ⟨J, hJ⟩ := exists_nat_ge (max ((max 4 (2 * d + 1) : ℕ) : ℝ) (e / (α / 2)))
  have hJnum : max (4 : ℕ) (2 * d + 1) ≤ J := by exact_mod_cast (le_max_left _ _).trans hJ
  have hJ4 : 4 ≤ J := (le_max_left _ _).trans hJnum
  have hJd : 2 * d + 1 ≤ J := (le_max_right _ _).trans hJnum
  have hJ0 : 0 < J := by omega
  have hJR : (0 : ℝ) < J := Nat.cast_pos.2 hJ0
  have hJloss : e ≤ (J : ℝ) * (α / 2) :=
    (div_le_iff₀ (by positivity : 0 < α / 2)).1 ((le_max_right _ _).trans hJ)
  obtain ⟨sZ, θZ, hsZ, hθZ, Z, hZm, _, hZos, hZ⟩ := hBoxes J hJ0
  obtain ⟨θ₁, hθ₁, hYZos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max
    hsH hsZ hCH hθZ hYm hZm hYos hZos
  let T (ω : Configuration d) := max (Y ω) (Z ω)
  have hTm : Measurable T := hYm.max hZm
  let s₁ := min sH sZ
  have hs₁ : 0 < s₁ := lt_min hsH hsZ
  let c : ℝ := (3 : ℝ) ^ k₀
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  obtain ⟨θ₂, hθ₂, hTC⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₁ hs₁ hθ₁
    (by positivity : 0 < c * 3 ^ (1 / s₁)) hTm measurable_const hYZos
    (isOsBond_const (d := d) (p := p) (zero_lt_one.trans_le hc) hs₁)
  let X₀ (ω : Configuration d) := max (T ω) c
  have hX₀ (ω : Configuration d) : 1 ≤ X₀ ω := hc.trans (le_max_right _ _)
  have hX₀os : IsOsBond d p X₀ s₁ θ₂ := by simpa only [min_self] using hTC
  have hPowOs := IsOsBond.pow (fun ω => (hX₀ ω).trans' zero_le_one) hθ₂ hJ0 hX₀os
  let δ := min (α / 2) (1 / (2 * (J : ℝ)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ₁ : δ ≤ 1 / (2 * (J : ℝ)) := min_le_right _ _
  have hδ₂ : δ < 1 := hδ₁.trans_lt (by
    rw [div_lt_one (by positivity)]
    have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast Nat.succ_le_of_lt hJ0
    linarith)
  choose K hK hLift using fun k => exists_cube_harmonic_lift_of_dirichlet_bounds hd0 k
  let P := 2 * ((d : ℝ) ^ 2 + 1) * (2 * (d : ℝ) ^ 2 + 8 * 3 ^ d * (d : ℝ) ^ 2 * Real.exp 1 + d)
  let B := CH * CM + 1 + √P
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨J, hJ4, s₁ / (J : ℝ), δ, θ₂ ^ J, by positivity, hδ, hδ₂, by positivity,
    fun ω => X₀ ω ^ J, (hTm.max measurable_const).pow_const _, fun ω => one_le_pow₀ (hX₀ ω),
    hPowOs, fun k => K k * B, fun k => mul_pos (hK k) hB, ?_⟩
  filter_upwards [hY, hZ] with ω hYω hZω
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
  have hXS : X₀ ω ≤ S := by
    apply (pow_le_pow_iff_left₀ (zero_le_one.trans (hX₀ ω)) (zero_le_one.trans hS) hJ0.ne').1
    simpa only [← heR] using hXY
  have hYS : Y ω ≤ S := ((le_max_left (Y ω) (Z ω)).trans (le_max_left (T ω) c)).trans hXS
  have hZS : Z ω ≤ S := ((le_max_right (Y ω) (Z ω)).trans (le_max_left (T ω) c)).trans hXS
  have hk₀n : k₀ ≤ n := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
    ((le_max_right (T ω) c).trans hXS)
  obtain ⟨hP, hHres, hHom⟩ := hYω m (hYS.trans hSm)
  have hGeo := hZω.2 n hZS
  have hSize : PartitionSizeLe ω U n := by
    refine ⟨hP, fun x hx => ?_⟩
    have hCube : x ∈ cube m (0 : Vertex d) :=
      mem_cube_zero_of_mem_cubeFinset (mem_cubeFinset_iff_vertices.2 hx)
    exact Nat.le_of_succ_le (hGeo.1 x (cube_subset_enl 1 m 0 hCube))
  have hSide : S ^ (2 * d + 1) ≤ R := by rw [heR]; exact pow_le_pow_right₀ hS hJd
  have hLoss : S ^ e * R ^ (-α) ≤ R ^ (-δ) :=
    (mesoscopic_loss_mul_decay_le n J hJloss).trans
      (Real.rpow_le_rpow_of_exponent_le hR (by dsimp [δ]; linarith [min_le_left (α / 2) (1 / (2 * (J : ℝ)))]))
  have hInv : R⁻¹ ≤ R ^ (-δ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  refine ⟨hSize, fun k f hf hLap => ?_⟩
  refine hLift k (hn.trans hm) hP hHres hSize hσ hCH.le hCM hSide hLoss
    (inverse_mesoscopic_side_le n J hJ0 hδ₁) hInv
    (hMeyers ω hP n m hm (hk₀n.trans hm) hHres hGeo) ?_ f hf hLap
  intro v hv
  let u := cubeExtend ω U v
  have hvEq : (fun x : ↥(crossingClusterVertices ω U) => u x.val) = v :=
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

end Rigidity.Proofs.Regularity
