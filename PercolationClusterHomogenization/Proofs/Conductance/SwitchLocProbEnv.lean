import PercolationClusterHomogenization.Proofs.Conductance.SwitchLocCompareEnv
import PercolationClusterHomogenization.Proofs.Conductance.Independence
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSwitchLocProb

/-!
# Display (5.31) of Armstrong and Dario with conductances

The weighted version of `Proofs/Cluster/GeneralSwitchLocProb.lean`. The event `CubeCapGood k V` is a
function of the occupied edges, so it fails with probability at most `C (2 · 3^{n-k} + 29)^d
exp(-c 3^k)` under the environment law, by the unit bound transported with
`environmentLaw_map_openEdges` (`exists_measure_not_envCubeCapGood_le`). With `k = ⌊n/(8d)⌋` the
pointwise comparison of `SwitchLocCompareEnv.lean` on this event and the deterministic bound off it
give, for `n ≥ 8d`, `E[(X - Y)²] ≤ C G² |q|₁² 3^{-n/4}`
(`exists_lintegral_sq_sub_envSwitchLoc_le`), where `X = |V|⁻¹ ⟨∇[u(·, V, q)]_𝒫, g⟩_V` for the
weighted minimizer and `Y` is the local version, measurable for the conductances inside `V`.

**Constant change.** The clamp level is `M = 2d λ⁻¹ K² 3^{(2d-1)n} G |q|₁` (the unit one times
`λ⁻¹`) and the constant `C` of the unit statement carries the factor `λ⁻²`, the powers of `λ⁻¹`
entering through `M²` and the comparison.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Localization of the partition at the cap `k`, uniformly** (proof of Lemma 5.7): `C` and `c`
are chosen before `P₀`. -/
theorem exists_measure_not_envCubeCapGood_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (V : TriadicCube d) (k : ℕ),
      ∃ S : Set (Environment d lam), MeasurableSet S ∧
        (∀ a, a ∉ S → CubeCapGood k V (openEdges a)) ∧
        environmentLaw d lam P₀ h.carried S ≤ ENNReal.ofReal (C * (2 * 3 ^ (V.scale - k) + 29) ^ d *
          Real.exp (-c * (3 : ℝ) ^ k)) := by
  obtain ⟨C, hC, c, hc, hS⟩ := exists_measure_not_cubeCapGood_le hd hpc
  refine ⟨C, hC, c, hc, fun P₀ h hp V k => ?_⟩
  subst hp
  obtain ⟨S, hSm, hSg, hSμ⟩ := hS V k
  refine ⟨openEdges ⁻¹' S, measurable_openEdges hSm, fun a ha => hSg _ ha, le_trans ?_ hSμ⟩
  calc environmentLaw d lam P₀ h.carried (openEdges ⁻¹' S)
      ≤ (environmentLaw d lam P₀ h.carried).map openEdges S :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = _ := by rw [environmentLaw_map_openEdges h.carried]

/-- **Localization of the partition at the cap `k`** under the environment law (Armstrong and
Dario, Proposition 4.9). -/
theorem exists_measure_not_envCubeCapGood_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (V : TriadicCube d) (k : ℕ),
      ∃ S : Set (Environment d lam), MeasurableSet S ∧
        (∀ a, a ∉ S → CubeCapGood k V (openEdges a)) ∧
        environmentLaw d lam P₀ h.carried S ≤ ENNReal.ofReal (C * (2 * 3 ^ (V.scale - k) + 29) ^ d *
          Real.exp (-c * (3 : ℝ) ^ k)) := by
  obtain ⟨C, hC, c, hc, H⟩ :=
    exists_measure_not_envCubeCapGood_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, c, hc, H P₀ h rfl⟩

/-- **Display (5.31), uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_sq_sub_envSwitchLoc_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ V : TriadicCube d, 8 * d ≤ V.scale → ∀ (q : Fin d → ℝ)
      (g : Vertex d → Fin d → ℝ) (G : ℝ), (∀ x i, |g x i| ≤ G) →
      ∫⁻ a, ENNReal.ofReal ((latticeEdgePairing V.toIntegerCube.vertices g
          (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor
              (openEdges a) x)) /
            V.latticeVolume -
          envSwitchLoc (V.scale / (8 * d)) V g q
            (2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ V.scale) ^ (2 * d - 1) *
                G *
              ∑ i, |q i|) a) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * G ^ 2 * (∑ i, |q i|) ^ 2 * (3 : ℝ) ^ (-(V.scale : ℝ) / 4)) := by
  have hd0 : 0 < d := by omega
  have hl : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨Cp, hCp, c, hc, hS⟩ := exists_measure_not_envCubeCapGood_le_unif hd hpc
  set B : ℕ := 40 * d ^ 2 with hB
  obtain ⟨KB, hKB, hKBk⟩ := exists_exp_neg_rpow_le_inv_pow hc one_pos B
  set K₄ := coarseGradConstant d ^ 4 with hK₄
  set C₁ : ℝ := 576 * d ^ 3 * (lam : ℝ)⁻¹ ^ 2 * K₄ with hC₁
  set C₂ : ℝ := 16 * d ^ 2 * (lam : ℝ)⁻¹ ^ 2 * K₄ * Cp * 31 ^ d * KB * 3 ^ B with hC₂
  refine ⟨C₁ + C₂, by positivity, fun P₀ h hp V hn q g G hg => ?_⟩
  subst hp
  set n := V.scale with hndef
  set k := n / (8 * d) with hkdef
  set Q := ∑ i, |q i| with hQdef
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0 ⟨0, hd0⟩)
  set M := 2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ n) ^ (2 * d - 1) * G *
      Q with hMdef
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨S, hSm, hSgood, hSμ⟩ := hS P₀ h rfl V k
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h8 : 8 * d * k ≤ n := Nat.mul_div_le n (8 * d)
  have hnk : n < 8 * d * (k + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < 8 * d by omega)
    rw [hkdef]
    linarith
  have hk2 : k + 2 < n := by
    have : 16 * k ≤ 8 * d * k := Nat.mul_le_mul_right k (by omega)
    omega
  set b₁ := 576 * d ^ 3 * (lam : ℝ)⁻¹ ^ 2 * coarseGradConstant d ^ 4 * G ^ 2 * Q ^ 2 *
    ((3 : ℝ) ^ k) ^ (4 * d - 1) / 3 ^ n with hb₁
  have hpt : ∀ a, ENNReal.ofReal ((latticeEdgePairing V.toIntegerCube.vertices g
      (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor (openEdges
          a) x)) /
        V.latticeVolume - envSwitchLoc k V g q M a) ^ 2) ≤
      ENNReal.ofReal b₁ + ENNReal.ofReal (4 * M ^ 2) * S.indicator 1 a := by
    intro a
    have hXM := abs_envSubcubePairing_le hd0 V q hg a
    have hYM := abs_envSwitchLoc_le (k := k) (V := V) g q hM0 a
    by_cases hω : a ∈ S
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      rw [← sq_abs]
      calc |_| ^ 2 ≤ (M + M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add hXM hYM)) 2
        _ = 4 * M ^ 2 := by ring
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have hgood := hSgood a hω
      refine ENNReal.ofReal_le_ofReal ?_
      rw [envSwitchLoc_eq_of_cubeCapGood hgood hk2 g q M]
      have hcl := abs_sub_max_min_le (Y := envSwitchLocValue k V g q a) hXM
      have hcmp := sq_sub_envSwitchLocValue_le hd0 hgood hk2 q hg
      calc _ ≤ (latticeEdgePairing V.toIntegerCube.vertices g
            (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor
                (openEdges a) x)) /
              V.latticeVolume - envSwitchLocValue k V g q a) ^ 2 := by
            rw [← sq_abs, ← sq_abs (_ - envSwitchLocValue k V g q a)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcl 2
        _ ≤ b₁ := hcmp
  have hint : ∫⁻ a, (ENNReal.ofReal b₁ + ENNReal.ofReal (4 * M ^ 2) * S.indicator 1 a)
      ∂(environmentLaw d lam P₀ h.carried) = ENNReal.ofReal b₁ + ENNReal.ofReal (4 * M ^ 2) *
        environmentLaw d lam P₀ h.carried S := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (measurable_one.indicator hSm), lintegral_indicator_one hSm]
  refine (lintegral_mono hpt).trans ?_
  rw [hint]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSμ zero_le)).trans ?_
  have hb0 : 0 ≤ b₁ := by rw [hb₁]; positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hb0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the good part
  have hgoodb : b₁ ≤ C₁ * G ^ 2 * Q ^ 2 * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
    have h := three_pow_cap_div_le h8
    have e : b₁ = C₁ * G ^ 2 * Q ^ 2 * (((3 : ℝ) ^ k) ^ (4 * d - 1) / 3 ^ n) := by
      rw [hb₁, hC₁, hK₄]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  -- the bad part
  have hbad : 4 * M ^ 2 * (Cp * (2 * 3 ^ (n - k) + 29) ^ d * Real.exp (-c * (3 : ℝ) ^ k)) ≤
      C₂ * G ^ 2 * Q ^ 2 * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
    set t : ℝ := 3 ^ n with ht
    set u : ℝ := 3 ^ k with hu
    have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num)
    have ht0 : 0 < t := by linarith
    have hu0 : 0 < u := by positivity
    have hexp : Real.exp (-c * u) ≤ KB * (u⁻¹) ^ B := by
      have := hKBk k
      rwa [Real.rpow_one] at this
    have htk : t ^ (5 * d) ≤ 3 ^ B * u ^ B := by
      rw [ht, hu, ← pow_mul, ← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h1 : n * (5 * d) ≤ 8 * d * (k + 1) * (5 * d) := Nat.mul_le_mul_right _ hnk.le
      have h2 : 8 * d * (k + 1) * (5 * d) = 40 * d ^ 2 + k * (40 * d ^ 2) := by ring
      rw [hB]
      linarith
    have hinv : t ^ (5 * d) * (u⁻¹) ^ B ≤ 3 ^ B := by
      rw [inv_pow]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hnk' : (2 * (3 : ℝ) ^ (n - k) + 29) ^ d ≤ 31 ^ d * t ^ d := by
      have h1 : (3 : ℝ) ^ (n - k) ≤ t := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have h3 : 2 * (3 : ℝ) ^ (n - k) + 29 ≤ 31 * t := by linarith
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h3 d
    have hM2 : M ^ 2 = 4 * d ^ 2 * (lam : ℝ)⁻¹ ^ 2 * K₄ * t ^ (2 * (2 * d - 1)) * G ^ 2 * Q ^ 2 :=
        by
      rw [hMdef, hK₄]
      ring
    have htpow : t ^ (2 * (2 * d - 1)) * t ^ d * t ≤ t ^ (5 * d) := by
      rw [← pow_add, ← pow_succ]
      exact pow_le_pow_right₀ ht1 (by omega)
    have hlast : t⁻¹ ≤ (3 : ℝ) ^ (-(n : ℝ) / 4) := by rw [ht]; exact inv_three_pow_le_three_rpow n
    have hA : 0 ≤ 16 * d ^ 2 * (lam : ℝ)⁻¹ ^ 2 * K₄ * G ^ 2 * Q ^ 2 * Cp * 31 ^ d * KB :=
        by positivity
    have key : t ^ (2 * (2 * d - 1)) * t ^ d * (u⁻¹) ^ B ≤ 3 ^ B * t⁻¹ := by
      rw [le_mul_inv_iff₀ ht0]
      calc t ^ (2 * (2 * d - 1)) * t ^ d * (u⁻¹) ^ B * t
          = (t ^ (2 * (2 * d - 1)) * t ^ d * t) * (u⁻¹) ^ B := by ring
        _ ≤ t ^ (5 * d) * (u⁻¹) ^ B := mul_le_mul_of_nonneg_right htpow (by positivity)
        _ ≤ 3 ^ B := hinv
    calc 4 * M ^ 2 * (Cp * (2 * 3 ^ (n - k) + 29) ^ d * Real.exp (-c * (3 : ℝ) ^ k))
        ≤ 4 * M ^ 2 * (Cp * (31 ^ d * t ^ d) * (KB * (u⁻¹) ^ B)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hnk' hCp)
            hexp (Real.exp_pos _).le (by positivity)) (by positivity)
      _ = (16 * d ^ 2 * (lam : ℝ)⁻¹ ^ 2 * K₄ * G ^ 2 * Q ^ 2 * Cp * 31 ^ d * KB) *
            (t ^ (2 * (2 * d - 1)) * t ^ d * (u⁻¹) ^ B) := by rw [hM2]; ring
      _ ≤ (16 * d ^ 2 * (lam : ℝ)⁻¹ ^ 2 * K₄ * G ^ 2 * Q ^ 2 * Cp * 31 ^ d * KB) * (3 ^ B * t⁻¹) :=
          mul_le_mul_of_nonneg_left key hA
      _ = C₂ * G ^ 2 * Q ^ 2 * t⁻¹ := by rw [hC₂]; ring
      _ ≤ C₂ * G ^ 2 * Q ^ 2 * (3 : ℝ) ^ (-(n : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hlast (by positivity)
  have e : (C₁ + C₂) * G ^ 2 * Q ^ 2 * (3 : ℝ) ^ (-(n : ℝ) / 4) =
      C₁ * G ^ 2 * Q ^ 2 * (3 : ℝ) ^ (-(n : ℝ) / 4) +
        C₂ * G ^ 2 * Q ^ 2 * (3 : ℝ) ^ (-(n : ℝ) / 4) := by ring
  rw [e]
  exact add_le_add hgoodb hbad

/-- **Display (5.31) of Armstrong and Dario** (every dimension `d ≥ 2`, `p > p_c(d)`). For
`n ≥ 8d` and `k = ⌊n/(8d)⌋`, the subcube pairing and its local version differ in mean square by at
most `C G² |q|₁² 3^{-n/4}`. -/
theorem exists_lintegral_sq_sub_envSwitchLoc_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : TriadicCube d, 8 * d ≤ V.scale → ∀ (q : Fin d → ℝ)
      (g : Vertex d → Fin d → ℝ) (G : ℝ), (∀ x i, |g x i| ≤ G) →
      ∫⁻ a, ENNReal.ofReal ((latticeEdgePairing V.toIntegerCube.vertices g
          (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor
              (openEdges a) x)) /
            V.latticeVolume -
          envSwitchLoc (V.scale / (8 * d)) V g q
            (2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ V.scale) ^ (2 * d - 1) *
                G *
              ∑ i, |q i|) a) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * G ^ 2 * (∑ i, |q i|) ^ 2 * (3 : ℝ) ^ (-(V.scale : ℝ) / 4)) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_sq_sub_envSwitchLoc_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
