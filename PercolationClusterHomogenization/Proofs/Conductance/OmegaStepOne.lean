import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeOmega
import PercolationClusterHomogenization.Proofs.Conductance.UniformMatrixEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaStepOne

/-!
# The decrease of `D_n` along `τ_n` with conductances

The weighted analogue of `Proofs/Cluster/GeneralOmegaStepOne.lean`. Following Step 1 of the proof
of Lemma 5.10 of Armstrong and Dario, let

`D_n = ∑ᵢ (E[ν(□_n, eᵢ)] + E[-μ(□_n, ā_{□_n} eᵢ)] - eᵢ · ā_{□_n} eᵢ)` (`envCubeOmegaD`).

Testing the minimum characterization of `ā_{□_{n+1}} eᵢ` with `ā_{□_n} eᵢ` gives
`D_{n+1} ≤ D_n - ∑ᵢ J_n(eᵢ) - ∑ᵢ I_n(ā_{□_n} eᵢ)` (`envCubeOmegaD_succ_le`), where `I_n`, `J_n` are
the increments of `E[-μ]` and `E[ν]`. After adding `C 3^{-n/4} |q|²` they are nonnegative quadratic
forms, which are compared on the bases `(eᵢ)`, `(ā_{□_n} eᵢ)` and `(ā⁻¹ eᵢ)` using the bounds of
display (5.22) on `ā_{□_n}` (`exists_envCubeAhomInvFinite_bounds`). For `n ≥ N`,

`D_{n+1} ≤ D_n - c τ_n + C 3^{-n/4}`

(`exists_envCubeOmegaD_succ_le`, display (5.45) of Step 1 of the proof of Lemma 5.10). The
statement is the unit one with `(hd, hpc)` replaced by `h : SourceAssumptions d lam P₀`; the
constants `c`, `C` are existentially quantified, and the weighted inputs carry the conductance
dependence. The pure lemmas of the unit file (`IsSlopeQuadratic.sum_single_le_of_nonneg`,
`sum_sq_mulVec_single_le_of_le`, `slopePolar_sq_le`, ...) are reused by import.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The `μ` part of Step 1: with `g(q) = I_n(q) + d K₁ |q|²` a nonnegative quadratic form, the sum
of the increments of `E[-μ]` along the columns of `ā_{□_n}` is at most `-τ^μ_n / H` plus an
error. -/
theorem neg_sum_envCubeMuIncrement_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) {C₁ K₁ G : ℝ} (hK₁0 : 0 ≤ K₁)
    (hI : ∀ q : Fin d → ℝ, -(K₁ * (∑ i, |q i|) ^ 2) ≤ envCubeMuIncrement h n q)
    (hinv' : envCubeAhomFinite h n * envCubeAhomInvFinite h n = 1)
    (hupn : ∀ x : Fin d → ℝ, envCubeMuMean h n x ≤ C₁ * d * ∑ i, x i ^ 2)
    (hAcol : ∀ j : Fin d,
      ∑ i, (envCubeAhomFinite h n *ᵥ Pi.single j 1) i ^ 2 ≤ G) :
    -∑ i, envCubeMuIncrement h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) ≤
      -(envCubeMuTau h n / ((d : ℝ) * (d * d * (4 * (C₁ * d)) ^ 2) + 1)) + d * K₁ * d * G := by
  set H := (d : ℝ) * (d * d * (4 * (C₁ * d)) ^ 2) + 1 with hHdef
  have hH : 0 < H := by positivity
  set A := envCubeAhomFinite h n with hAdef
  set B := envCubeAhomInvFinite h n with hBdef
  set gI : (Fin d → ℝ) → ℝ := fun q => envCubeMuIncrement h n q + d * K₁ * ∑ i, q i ^ 2 with hgI
  have hgI0 : ∀ q, 0 ≤ gI q := add_mul_sum_sq_nonneg_of_neg_le hK₁0 hI
  have hgIq : IsSlopeQuadratic gI :=
    ((isSlopeQuadratic_envCubeMuMean h n).sub
      (isSlopeQuadratic_envCubeMuMean h (n + 1))).add_mul_sum_sq _
  have htr := hgIq.sum_single_le_of_nonneg hgI0 hinv'
  have hs : ∀ b : Fin d, ∑ k, (Pi.single b 1 : Fin d → ℝ) k ^ 2 = 1 := fun b => by
    rw [Finset.sum_eq_single b (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have hBcol : ∀ i a : Fin d, (B *ᵥ Pi.single i 1) a ^ 2 ≤ (4 * (C₁ * d)) ^ 2 := fun i a => by
    have e : (B *ᵥ Pi.single i 1) a = slopePolar (envCubeMuMean h n) a i := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [e]
    exact slopePolar_sq_le (fun x => ENNReal.toReal_nonneg)
      (fun x => (hupn x).trans_eq (by ring)) a i
  have hBsum : (d : ℝ) * ∑ i, ∑ a, (B *ᵥ Pi.single i 1) a ^ 2 ≤ H := by
    have h1 : ∑ i : Fin d, ∑ a : Fin d, (B *ᵥ Pi.single i 1) a ^ 2 ≤
        ∑ _i : Fin d, ∑ _a : Fin d, (4 * (C₁ * d)) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hBcol i a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d)
    rw [hHdef]
    nlinarith
  have hsumA0 : 0 ≤ ∑ j, gI (A *ᵥ Pi.single j 1) := Finset.sum_nonneg fun j _ => hgI0 _
  have hτμ : envCubeMuTau h n ≤ ∑ i, gI (Pi.single i 1) := by
    refine Finset.sum_le_sum fun i _ => max_le ?_ (hgI0 _)
    simp only [hgI, hs]
    nlinarith
  have hμpart : -∑ i, envCubeMuIncrement h n (A *ᵥ Pi.single i 1) ≤
      -(envCubeMuTau h n / H) + d * K₁ * d * G := by
    have k1 : envCubeMuTau h n ≤ H * ∑ j, gI (A *ᵥ Pi.single j 1) :=
      hτμ.trans (htr.trans (mul_le_mul_of_nonneg_right hBsum hsumA0))
    have k2 : ∑ j, gI (A *ᵥ Pi.single j 1) ≤
        ∑ i, envCubeMuIncrement h n (A *ᵥ Pi.single i 1) + d * K₁ * d * G := by
      simp only [hgI]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ j, ∑ i, (A *ᵥ Pi.single j 1) i ^ 2 ≤ ∑ _j : Fin d, G :=
        Finset.sum_le_sum fun j _ => hAcol j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ d * K₁)
      linarith
    have k3 : envCubeMuTau h n / H ≤ ∑ j, gI (A *ᵥ Pi.single j 1) := by
      rw [div_le_iff₀ hH]
      linarith
    linarith
  exact hμpart

/-- The `ν` part of Step 1: with `g(ξ) = J_n(ξ) + d K₂ |ξ|²` a nonnegative quadratic form, the
sum of the increments of `E[ν]` along the basis is at most `-τ^ν_n / (d F + 1)` plus an error. -/
theorem neg_sum_envCubeNuIncrement_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) {K₂ : ℝ} (hK₂0 : 0 ≤ K₂)
    (hJ : ∀ ξ : Fin d → ℝ, -(K₂ * (∑ i, |ξ i|) ^ 2) ≤ envCubeNuIncrement h n ξ) :
    -∑ i : Fin d, envCubeNuIncrement h n (Pi.single i 1) ≤
      -(envCubeNuTau h n /
        (d * (∑ i : Fin d, ∑ a, ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) a ^ 2) + 1)) +
        d * K₂ * d := by
  set F := ∑ i : Fin d, ∑ a, ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) a ^ 2 with hFdef
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hs : ∀ b : Fin d, ∑ k, (Pi.single b 1 : Fin d → ℝ) k ^ 2 = 1 := fun b => by
    rw [Finset.sum_eq_single b (fun k _ hk => by simp [hk]) (by simp)]
    simp
  set gJ : (Fin d → ℝ) → ℝ := fun ξ => envCubeNuIncrement h n ξ + d * K₂ * ∑ i, ξ i ^ 2 with hgJ
  have hgJ0 : ∀ ξ, 0 ≤ gJ ξ := add_mul_sum_sq_nonneg_of_neg_le hK₂0 hJ
  have hgJq : IsSlopeQuadratic gJ :=
    ((isSlopeQuadratic_envCubeNuMean h n).sub
      (isSlopeQuadratic_envCubeNuMean h (n + 1))).add_mul_sum_sq _
  have hsumJ0 : 0 ≤ ∑ j, gJ (Pi.single j 1) := Finset.sum_nonneg fun j _ => hgJ0 _
  have hτν : envCubeNuTau h n ≤ d * F * ∑ j, gJ (Pi.single j 1) := by
    have h1 : ∀ i : Fin d, max (envCubeNuIncrement h n ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1)) 0 ≤
        d * (∑ a, ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) a ^ 2) * ∑ j, gJ (Pi.single j 1) := by
      intro i
      refine (max_le ?_ (hgJ0 _)).trans (hgJq.le_of_nonneg hgJ0 _)
      simp only [hgJ]
      have : 0 ≤ d * K₂ * ∑ a, ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) a ^ 2 := by positivity
      linarith
    calc envCubeNuTau h n ≤ ∑ i : Fin d,
          d * (∑ a, ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) a ^ 2) * ∑ j, gJ (Pi.single j 1) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = d * F * ∑ j, gJ (Pi.single j 1) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hνpart : -∑ i : Fin d, envCubeNuIncrement h n (Pi.single i 1) ≤
      -(envCubeNuTau h n / (d * F + 1)) + d * K₂ * d := by
    have e : ∑ j : Fin d, gJ (Pi.single j 1) =
        ∑ i : Fin d, envCubeNuIncrement h n (Pi.single i 1) + d * K₂ * d := by
      simp only [hgJ, hs, mul_one]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have k3 : envCubeNuTau h n / (d * F + 1) ≤ ∑ j, gJ (Pi.single j 1) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact hνpart

/-- **Step 1 of the proof of Lemma 5.10, uniformly** (display (5.45)): `c`, `C` and `N` are chosen
before `P₀`. -/
theorem exists_envCubeOmegaD_succ_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n →
      envCubeOmegaD h (n + 1) ≤ envCubeOmegaD h n - c * envCubeTau h n +
        C * (1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨c₀, C₀, hc₀, -, N₁, hN₁⟩ := exists_envCubeAhomInvFinite_bounds_unif hd hpc
  obtain ⟨σlo, σhi, hσlo, hσb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  set Fu : ℝ := d / σlo ^ 2 with hFu
  have hFu0 : 0 ≤ Fu := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_envCubeAhomInvFinite_mul_envCubeAhomFinite_unif hd hpc
  obtain ⟨C₁, hC₁, hup⟩ := exists_lintegral_neg_envCubeMu_le_unif hd hpc
  obtain ⟨Cμ, hCμ, cμ, hcμ, hIμ⟩ := exists_neg_le_envCubeMuIncrement_unif hd hpc
  obtain ⟨Cν, hCν, hJν⟩ := exists_neg_le_envCubeNuIncrement_unif hd hpc
  set H := (d : ℝ) * (d * d * (4 * (C₁ * d)) ^ 2) + 1 with hHdef
  have hH : 0 < H := by positivity
  set Kμ := Cμ * (1 + 1 / cμ) with hKμ
  have hKμ0 : 0 ≤ Kμ := by positivity
  set G := 1 / (4 * c₀ ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨min (1 / H) (1 / (d * Fu + 1)), by positivity, d * Kμ * d * G + d * Cν * d,
    by positivity, max N₁ N₂, fun P₀ h hp n hn => ?_⟩
  subst hp
  have hN₁ := hN₁ P₀ h rfl
  have hN₂ := hN₂ P₀ h rfl
  have hup := hup P₀ h rfl
  have hIμ := hIμ P₀ h rfl
  have hJν := hJν P₀ h rfl
  set F := ∑ i : Fin d, ∑ a, ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) a ^ 2 with hFdef
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hFle : F ≤ Fu :=
    sum_sq_envCubeAhom_inv_mulVec_le h hσlo (fun σ hσ => (hσb P₀ h rfl σ hσ).1)
  obtain ⟨hinv, hinv'⟩ := hN₂ n (le_of_max_le_right hn)
  obtain ⟨hinv1, -⟩ := hN₂ (n + 1) (by have := le_of_max_le_right hn; omega)
  have hb := hN₁ n (le_of_max_le_left hn)
  set A := envCubeAhomFinite h n with hAdef
  set B := envCubeAhomInvFinite h n with hBdef
  set E := 1 / √(√((3 : ℝ) ^ n)) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hstep := envCubeOmegaD_succ_le h hinv1
  -- the `μ` part
  set K₁ := Kμ * E with hK₁
  have hK₁0 : 0 ≤ K₁ := mul_nonneg hKμ0 hE0
  have hI : ∀ q : Fin d → ℝ, -(K₁ * (∑ i, |q i|) ^ 2) ≤ envCubeMuIncrement h n q := fun q => by
    have h1 := hIμ n q
    have h2 := exp_neg_mul_three_pow_le hcμ n
    have hq : 0 ≤ (∑ i, |q i|) ^ 2 := sq_nonneg _
    have h3 : Cμ * ((∑ i, |q i|) ^ 2 * (E + Real.exp (-cμ * (3 : ℝ) ^ n))) ≤
        K₁ * (∑ i, |q i|) ^ 2 := by
      have h4 : E + Real.exp (-cμ * (3 : ℝ) ^ n) ≤ (1 + 1 / cμ) * E := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hCμ hq)
      calc Cμ * ((∑ i, |q i|) ^ 2 * (E + Real.exp (-cμ * (3 : ℝ) ^ n))) =
            Cμ * (∑ i, |q i|) ^ 2 * (E + Real.exp (-cμ * (3 : ℝ) ^ n)) := by ring
        _ ≤ Cμ * (∑ i, |q i|) ^ 2 * ((1 + 1 / cμ) * E) := h5
        _ = K₁ * (∑ i, |q i|) ^ 2 := by rw [hK₁, hKμ]; ring
    linarith
  have hupn : ∀ x : Fin d → ℝ, envCubeMuMean h n x ≤ C₁ * d * ∑ i, x i ^ 2 := fun x => by
    have h1 : envCubeMuMean h n x ≤ C₁ * (∑ i, |x i|) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hup ⟨n, 0⟩ x)
    have h2 := mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul x) hC₁
    linarith
  have hAcol : ∀ j : Fin d, ∑ i, (A *ᵥ Pi.single j 1) i ^ 2 ≤ G := fun j =>
    sum_sq_mulVec_single_le_of_le hc₀ (fun q => (hb q).1) hinv j
  have hμpart := neg_sum_envCubeMuIncrement_le h n hK₁0 hI hinv' hupn hAcol
  -- the `ν` part
  set K₂ := Cν * E with hK₂
  have hK₂0 : 0 ≤ K₂ := mul_nonneg hCν hE0
  have hJ : ∀ ξ : Fin d → ℝ, -(K₂ * (∑ i, |ξ i|) ^ 2) ≤ envCubeNuIncrement h n ξ := fun ξ => by
    have h1 := hJν n ξ
    have h2 := one_div_sqrt_three_pow_le n
    have hq : 0 ≤ Cν * (∑ i, |ξ i|) ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 hq
    have e : Cν * (∑ i, |ξ i|) ^ 2 / √3 ^ n = Cν * (∑ i, |ξ i|) ^ 2 * (1 / √3 ^ n) := by ring
    rw [e] at h1
    have e2 : Cν * (∑ i, |ξ i|) ^ 2 * E = K₂ * (∑ i, |ξ i|) ^ 2 := by rw [hK₂]; ring
    linarith
  have hνpart := neg_sum_envCubeNuIncrement_le h n hK₂0 hJ
  -- conclusion
  have hτμ0 := envCubeMuTau_nonneg h n
  have hτν0 := envCubeNuTau_nonneg h n
  set c := min (1 / H) (1 / (d * Fu + 1)) with hc
  have hcF : c ≤ 1 / (d * F + 1) := (min_le_right _ _).trans
    (one_div_le_one_div_of_le (by positivity)
    (by have := mul_le_mul_of_nonneg_left hFle (Nat.cast_nonneg (α := ℝ) d); linarith))
  have hcμ' : c * envCubeMuTau h n ≤ envCubeMuTau h n / H :=
    calc c * envCubeMuTau h n ≤ 1 / H * envCubeMuTau h n :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hτμ0
      _ = envCubeMuTau h n / H := by ring
  have hcν' : c * envCubeNuTau h n ≤ envCubeNuTau h n / (d * F + 1) :=
    calc c * envCubeNuTau h n ≤ 1 / (d * F + 1) * envCubeNuTau h n :=
          mul_le_mul_of_nonneg_right hcF hτν0
      _ = envCubeNuTau h n / (d * F + 1) := by ring
  have herr : d * K₁ * d * G + d * K₂ * d = (d * Kμ * d * G + d * Cν * d) * E := by
    rw [hK₁, hK₂]
    ring
  have htau : envCubeTau h n = envCubeMuTau h n + envCubeNuTau h n := rfl
  rw [htau, mul_add]
  linarith

/-- **Step 1 of the proof of Lemma 5.10** (Armstrong and Dario, display (5.45), with
conductances): there are `c > 0`, `C` and `N` with, for every `n ≥ N`,
`D_{n+1} ≤ D_n - c τ_n + C 3^{-n/4}`. -/
theorem exists_envCubeOmegaD_succ_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      envCubeOmegaD h (n + 1) ≤ envCubeOmegaD h n - c * envCubeTau h n +
        C * (1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨c, hc, C, hC, N, H⟩ :=
    exists_envCubeOmegaD_succ_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨c, hc, C, hC, N, H P₀ h rfl⟩

end Rigidity.Conductance
