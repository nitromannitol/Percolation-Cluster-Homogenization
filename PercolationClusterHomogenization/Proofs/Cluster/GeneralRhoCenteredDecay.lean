import PercolationClusterHomogenization.Proofs.Cluster.GeneralRhoCenteredRates
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRhoCenteredAssembly
import PercolationClusterHomogenization.Proofs.Partition.MinimalScaleCombined
import PercolationClusterHomogenization.Proofs.Cluster.GeneralBoundN

/-!
# Geometric bounds with a fixed partition cap
-/

open MeasureTheory LatticeProb.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Percolation

variable {d : ℕ}

private theorem centered_localization_le {a X : ℝ} (ha : 0 < a) (hX : 1 ≤ X) :
    Real.exp (-a * X) * X ^ (1 / 8 : ℝ) ≤ (1 / a) * X ^ (-(1 / 8 : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hax : 0 < a * X := mul_pos ha hX0
  have haxexp : a * X ≤ Real.exp (a * X) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hexp : Real.exp (-a * X) ≤ 1 / (a * X) := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) hax).2 haxexp
  have hxe : X ^ (1 / 8 : ℝ) ≤ X ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  calc
    _ ≤ (1 / (a * X)) * X ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hexp (by positivity)
    _ ≤ (1 / (a * X)) * X ^ (7 / 8 : ℝ) := mul_le_mul_of_nonneg_left hxe (by positivity)
    _ = _ := by
      rw [one_div_mul_eq_div, one_div_mul_eq_div]
      apply (div_eq_div_iff (by positivity) ha.ne').2
      have hx : X ^ (-(1 / 8 : ℝ)) * X = X ^ (7 / 8 : ℝ) := by
        calc _ = X ^ (-(1 / 8 : ℝ)) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hX0]; norm_num
      calc _ = a * X ^ (7 / 8 : ℝ) := by ring
        _ = a * (X ^ (-(1 / 8 : ℝ)) * X) := by rw [hx]
        _ = _ := by ring

private theorem three_pow_centered_decay {b : ℝ} {n : ℕ} (hb : b ≤ -(1 / 8 : ℝ)) :
    ((3 : ℝ) ^ n) ^ b ≤ ((3 : ℝ) ^ (-(1 / 8 : ℝ))) ^ n := by
  rw [← Real.rpow_mul_natCast (by norm_num) (-(1 / 8 : ℝ)) n,
    mul_comm (-(1 / 8 : ℝ)) (n : ℝ), Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hb

/-- The mean and the fixed-cap errors decay jointly at a geometric rate which may depend on the law. -/
theorem centered_rho_and_comparison_decay (hd : 0 < d) (S : ℝ)
    {C r A a : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ AT AY ρ : ℝ, 0 ≤ AT ∧ 0 ≤ AY ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n m : ℕ, n ≤ m →
      let ℓ := n / centeredRhoCapDivisor d
      let X := (3 : ℝ) ^ n
      C * r ^ n + A * Real.exp (-a * X) * cubeRhoCap d S ℓ + X ^ (-(1 / 8 : ℝ)) +
          rhoSubaddConst d S ℓ * (1 / √X) ≤ AT * ρ ^ n ∧
      comparisonCap d ℓ * (1 / √((3 : ℝ) ^ m)) ≤ AY * ρ ^ n := by
  obtain ⟨B, hB, hsub⟩ := rhoSubaddConst_centeredCap_mul_le d S
  let G : ℝ := 3 ^ d / 4 * S ^ 2 * d + d * d * coarseGradConstant d ^ 2 + 1
  let AY : ℝ := 1 + 2 * d + 2 * 3 ^ d * √(4 * d * d * Real.exp 1)
  let g : ℝ := (3 : ℝ) ^ (-(1 / 8 : ℝ))
  let ρ := max r g
  have hg : 0 < g := by dsimp [g]; positivity
  have hg1 : g < 1 := by
    unfold g
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hAY : 0 ≤ AY := by dsimp [AY]; positivity
  refine ⟨C + A * G / a + 1 + B, AY, ρ, by positivity, hAY,
    hg.trans_le (le_max_right _ _), max_lt hr1 hg1, fun n m hnm => ?_⟩
  dsimp only
  let ℓ := n / centeredRhoCapDivisor d
  let X : ℝ := (3 : ℝ) ^ n
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hgρ : g ^ n ≤ ρ ^ n := pow_le_pow_left₀ hg.le (le_max_right _ _) n
  have hrρ : r ^ n ≤ ρ ^ n := pow_le_pow_left₀ hr0 (le_max_left _ _) n
  have hsmall : X ^ (-(1 / 8 : ℝ)) ≤ ρ ^ n :=
    (three_pow_centered_decay le_rfl).trans hgρ
  have hquarter : X ^ (-(1 / 4 : ℝ)) ≤ ρ ^ n :=
    (three_pow_centered_decay (by norm_num)).trans hgρ
  constructor
  · have hloc : A * Real.exp (-a * X) * cubeRhoCap d S ℓ ≤
        (A * G / a) * ρ ^ n := by
      calc
        _ ≤ A * Real.exp (-a * X) * (G * X ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left (cubeRhoCap_centered_le d S n) (by positivity)
        _ = (A * G) * (Real.exp (-a * X) * X ^ (1 / 8 : ℝ)) := by ring
        _ ≤ (A * G) * ((1 / a) * X ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (centered_localization_le ha hX) (by dsimp [G]; positivity)
        _ = (A * G / a) * X ^ (-(1 / 8 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by dsimp [G]; positivity)
    have hmean := mul_le_mul_of_nonneg_left hrρ hC
    have hs := (hsub n).trans (mul_le_mul_of_nonneg_left hquarter hB)
    linarith only [hloc, hmean, hsmall, hs]
  · have hpow : (((3 : ℝ) ^ ℓ) ^ d) ≤ X ^ (1 / 8 : ℝ) := by
      apply (three_pow_centeredRhoCap_pow_le d n d).trans
      refine Real.rpow_le_rpow_of_exponent_le hX ?_
      have hD : (0 : ℝ) < centeredRhoCapDivisor d := by
        exact_mod_cast centeredRhoCapDivisor_pos d
      rw [div_le_iff₀ hD]
      unfold centeredRhoCapDivisor
      push_cast
      linarith
    have hinv : 1 / √((3 : ℝ) ^ m) ≤ X ^ (-(1 / 2 : ℝ)) := by
      have hm : X ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hnm
      have e : 1 / √((3 : ℝ) ^ m) = ((3 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, one_div]
      rw [e]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hm (by norm_num)
    calc
      _ ≤ (AY * ((3 : ℝ) ^ ℓ) ^ d) * (1 / √((3 : ℝ) ^ m)) :=
        mul_le_mul_of_nonneg_right (comparisonCap_le hd ℓ) (by positivity)
      _ ≤ (AY * X ^ (1 / 8 : ℝ)) * X ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hAY) hinv (by positivity) (by positivity)
      _ = AY * X ^ (-(3 / 8 : ℝ)) := by rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((three_pow_centered_decay (by norm_num)).trans hgρ) hAY

/-- The origin-cube form of Proposition 5.2 with a dimension-only probability exponent. -/
theorem exists_cubeSubaddGood_tail_centered_of_decay [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → cubeOmegaD (d := d) p n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * cubeTau (d := d) p l) :
    ∃ K lam c K' : ℝ, 0 ≤ K ∧ 0 < lam ∧ lam < 1 ∧ 0 < c ∧ 0 ≤ K' ∧
      ∀ m : ℕ, latticeBondLaw d p {ω | ¬ CubeSubaddGood p ω ⟨m, 0⟩ K lam} ≤
        ENNReal.ofReal (K' * Real.exp (-c * ((3 : ℝ) ^ m) ^ centeredRhoTailExponent d)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, r, A, a, hC, hr13, hr1, hA, ha, a₁, ha₁, C₂, hC₂, c, hc, htail⟩ :=
    exists_cubeRho_centered_tail_of_decay hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 h59
  let S : ℝ := ∑ i, ∑ j, |((cubeAhom (d := d) p)⁻¹) i j|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSb : ∀ v : Fin d → ℝ, ∑ i, |((cubeAhom (d := d) p)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i| :=
    sum_abs_mulVec_le _
  obtain ⟨AT, AY, ρ, hAT, hAY, hρ, hρ1, hdecay⟩ :=
    centered_rho_and_comparison_decay hd0 S hC (by linarith) hr1 hA ha
  let τ := 2 * (d - 1)
  obtain ⟨E, _, ⟨CE, cE, sE, hCE, hcE, _, hsE, hE⟩, Cf, hCf⟩ :=
    exists_events_sum_pow_partitionCube_le_with_exponent hd hpc τ
  let M : ℝ := d * d * coarseGradConstant d ^ 2 * max Cf 0
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let l := √ρ
  let lam := √l
  have hl : 0 < l := Real.sqrt_pos.2 hρ
  have hl1 : l < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hρ.le hρ1
  have hlam : 0 < lam := Real.sqrt_pos.2 hl
  have hlam1 : lam < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hl.le hl1
  have hlsq : l ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hlamsq : lam ^ 2 = l := Real.sq_sqrt hl.le
  let B : ℝ := AT + d * AY * S + d / 2 * (2 * d * AY * S +
    √(4 * d * (M + 1) * (AT + AY * S)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let G : ℝ := 3 ^ d / 4 * S ^ 2 * d + d * d * coarseGradConstant d ^ 2 + 1
  have hG : 0 < G := by dsimp [G]; positivity
  let b := min a₁ (min c (2 / G ^ 2))
  have hb : 0 < b := lt_min ha₁ (lt_min hc (by positivity))
  have hba : b ≤ a₁ := min_le_left _ _
  have hbc : b ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hbG : b ≤ 2 / G ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  let e := centeredRhoTailExponent d
  have he : 0 < e := centeredRhoTailExponent_pos d
  obtain ⟨K₀, hK₀, habsorb⟩ := exists_three_pow_mul_exp_rpow_le (d := d) hb he
  let c₀ := min (b / 2) cE
  have hc₀ : 0 < c₀ := lt_min (by positivity) hcE
  let K₁ : ℝ := (2 + 2 * C₂.toReal + (27 : ℝ) ^ d) * K₀ + CE.toReal
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hsE' : e ≤ sE := by
    rw [hsE]
    unfold e centeredRhoTailExponent
    have hD : (0 : ℝ) < centeredRhoCapDivisor d := by
      exact_mod_cast centeredRhoCapDivisor_pos d
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [one_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hi : d + τ + 1 ≤ centeredRhoCapDivisor d := by
      unfold τ centeredRhoCapDivisor
      omega
    have hi' : ((d + τ + 1 : ℕ) : ℝ) ≤ centeredRhoCapDivisor d := by exact_mod_cast hi
    linarith
  refine ⟨B / lam, lam, c₀, K₁ + Real.exp (c₀ * 3 ^ 24), by positivity, hlam, hlam1, hc₀,
    by positivity, fun m => ?_⟩
  let n := m / 2
  let j := m - n - 3
  let ℓ := n / centeredRhoCapDivisor d
  let X : ℝ := (3 : ℝ) ^ n
  let Y : ℝ := ((3 : ℝ) ^ m) ^ e
  have hY0 : 0 ≤ Y := by dsimp [Y]; positivity
  have hD2 : 2 ≤ centeredRhoCapDivisor d := by unfold centeredRhoCapDivisor; omega
  by_cases hm : m < 24
  · have hYm : Y ≤ (3 : ℝ) ^ m := by
      have hD := centeredRhoCapDivisor_pos d
      apply three_pow_rpow_le_three_pow hD
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hY24 := hYm.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm.le)
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ Real.exp (c₀ * 3 ^ 24) * Real.exp (-c₀ * Y) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hY24 hc₀.le])
    rw [add_mul]
    linarith only [h1, mul_nonneg hK₁ (Real.exp_pos (-c₀ * Y)).le]
  have hm24 : 24 ≤ m := by omega
  have hnm : n ≤ m := Nat.div_le_self _ _
  have hsplit : n + 3 + j = m := by dsimp [n, j]; omega
  have hℓn : ℓ ≤ n := Nat.div_le_self _ _
  let u := X ^ (-(1 / 8 : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let T := C * r ^ n + A * Real.exp (-a * X) * cubeRhoCap d S ℓ + u +
    rhoSubaddConst d S ℓ * (1 / √X)
  let J := comparisonCap d ℓ * (1 / √((3 : ℝ) ^ m))
  let U : TriadicCube d := ⟨m, 0⟩
  let F := {ω : Configuration d | ¬ (PartitionSizeLe ω U ℓ ∧ cubeRho p ω U ≤ T)}
  have hsub : {ω : Configuration d | ¬ CubeSubaddGood p ω U (B / lam) lam} ⊆ F ∪ E m := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, F, Set.mem_setOf_eq, not_or, not_not] at hn
    obtain ⟨⟨hsize, hrho⟩, hmom⟩ := hn
    have hmom' := hCf ω hsize.1 m hmom
    have hvolume : (3 : ℝ) ^ (d * m) = U.latticeVolume := by
      rw [show U.latticeVolume = ((3 : ℝ) ^ m) ^ d from rfl, ← pow_mul, Nat.mul_comm]
    have hμbound : cubeMuBound ω U ≤ M := by
      rw [cubeMuBound, div_le_iff₀ U.latticeVolume_pos]
      have hpow : ∀ z : Vertex d,
          TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ τ =
            (3 : ℝ) ^ (τ * (partitionCube ω z).scale) := by
        intro z
        rw [stoppingSize_goodCubes_eq hsize.1, ← pow_mul, Nat.mul_comm]
      have hs : (∑ z ∈ U.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ τ) ≤
            max Cf 0 * U.latticeVolume := by
        simp only [hpow]
        refine hmom'.trans ?_
        rw [hvolume]
        exact mul_le_mul_of_nonneg_right (le_max_left Cf 0) U.latticeVolume_pos.le
      exact (mul_le_mul_of_nonneg_left hs (by positivity :
        (0 : ℝ) ≤ d * d * coarseGradConstant d ^ 2)).trans_eq (by dsimp [M]; ring)
    obtain ⟨hT, hJ⟩ := hdecay n m hnm
    have h0T : 0 ≤ T := (cubeRho_nonneg hd0 p ω U).trans hrho
    have h0J : 0 ≤ J := mul_nonneg (comparisonCap_nonneg d ℓ) (by positivity)
    have htest : ((1 : ℝ) ^ (4 * d + 1) * ρ ^ n) ^ 2 ≤ (l ^ n) ^ 4 := by
      simp only [one_pow, one_mul, ← hlsq, ← pow_mul]
      apply le_of_eq
      congr 1
      omega
    have hrates := minimalset_bound_le hd0 hS (w := 1) (Λ := M) le_rfl hρ.le hl.le hl1.le
      h0T (by simpa only [one_pow, one_mul] using hT)
      h0J (by simpa only [one_pow, one_mul] using hJ)
      (by simp only [one_pow, mul_one]; exact le_rfl) hAT hAY hM htest
    have hml : l ^ n ≤ lam ^ m / lam := by
      rw [← hlamsq, ← pow_mul, le_div_iff₀ hlam, ← pow_succ]
      exact pow_le_pow_of_le_one hlam.le hlam1.le (by dsimp [n]; omega)
    apply hω
    refine cubeSubaddGood_of_bounds hd0 p hsize.1
      (hsize.resolved subset_rfl (hℓn.trans hnm)) hS hSb hrho
      (cubeComparisonError_le_of_sizeLe hd0 hsize) hμbound ?_
    have hmul := mul_le_mul_of_nonneg_left hml hB
    have heq : B * (lam ^ m / lam) = B / lam * lam ^ U.scale := by
      change B * (lam ^ m / lam) = _ * lam ^ m
      ring
    exact hrates.trans (hmul.trans_eq heq)
  have hF := htail hSb n j ℓ hℓn u hu
  rw [hsplit] at hF
  have hYa : Y ≤ (3 : ℝ) ^ (ℓ + 3) := three_pow_centeredRhoTailExponent_le d m
  have hYn : Y ≤ X := by
    apply three_pow_rpow_le_three_pow (centeredRhoCapDivisor_pos d)
    have hhn : m ≤ 4 * n := by dsimp [n]; omega
    have hDn : 4 * n ≤ 2 * centeredRhoCapDivisor d * n :=
      Nat.mul_le_mul_right n (by omega)
    exact hhn.trans hDn
  have hYh := centeredRho_hoeffding_exponent_le hd hm24 S
  dsimp only at hYh
  have hmodel (a' Z : ℝ) (hba' : b ≤ a') (hZ : Y ≤ Z) :
      Real.exp (-a' * Z) ≤ Real.exp (-b * Y) := by
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_right hba' hY0
    have h2 := mul_le_mul_of_nonneg_left hZ (hb.le.trans hba')
    linarith
  have hxa := hmodel a₁ _ hba hYa
  have hxc := hmodel c X hbc hYn
  have hxh : Real.exp (-(2 * ((3 : ℝ) ^ j) ^ d * u ^ 2 / cubeRhoCap d S ℓ ^ 2)) ≤
      Real.exp (-b * Y) := by
    apply Real.exp_le_exp.2
    have h := (mul_le_mul_of_nonneg_right hbG hY0).trans (show
      (2 / G ^ 2) * Y ≤ 2 * ((3 : ℝ) ^ j) ^ d * u ^ 2 / cubeRhoCap d S ℓ ^ 2 from hYh)
    linarith
  have hC2 : (2 : ℝ≥0∞) * C₂ = ENNReal.ofReal (2 * C₂.toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hC₂]
    norm_num
  rw [hC2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hF
  have hFest : latticeBondLaw d p F ≤ ENNReal.ofReal
      ((2 + 2 * C₂.toReal + (27 : ℝ) ^ d) * K₀ * Real.exp (-(b / 2) * Y)) := by
    refine hF.trans (ENNReal.ofReal_le_ofReal ?_)
    let V := ((3 : ℝ) ^ m) ^ d
    have hV : 1 ≤ V := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hV' : ((3 : ℝ) ^ (3 + j)) ^ d ≤ V :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
        (show 3 + j ≤ m by omega)) d
    have hcoef : 0 ≤ 2 + 2 * C₂.toReal + (27 : ℝ) ^ d := by positivity
    have hleft := mul_le_mul_of_nonneg_left hxa (show 0 ≤ V * 2 by positivity)
    have hmid := mul_le_mul hV' (mul_le_mul_of_nonneg_left hxc (by positivity :
      (0 : ℝ) ≤ 2 * C₂.toReal)) (by positivity) (by positivity : 0 ≤ V)
    have hright := mul_le_mul (show (27 : ℝ) ^ d ≤ V * (27 : ℝ) ^ d by
      simpa using mul_le_mul_of_nonneg_right hV (by positivity : (0 : ℝ) ≤ (27 : ℝ) ^ d))
      hxh (by positivity) (by positivity)
    have ha' := mul_le_mul_of_nonneg_left (habsorb m) hcoef
    change (V * (2 * Real.exp (-a₁ * (3 : ℝ) ^ (ℓ + 3))) +
        ((3 : ℝ) ^ (3 + j)) ^ d * (2 * C₂.toReal * Real.exp (-c * X))) +
          (27 : ℝ) ^ d * Real.exp (-(2 * ((3 : ℝ) ^ j) ^ d * u ^ 2 /
            cubeRhoCap d S ℓ ^ 2)) ≤ _
    exact (by nlinarith only [hleft, hmid, hright] :
      _ ≤ (2 + 2 * C₂.toReal + (27 : ℝ) ^ d) * (V * Real.exp (-b * Y))).trans
      (ha'.trans_eq (by ring))
  have hEest : latticeBondLaw d p (E m) ≤ ENNReal.ofReal (CE.toReal * Real.exp (-cE * Y)) := by
    refine (hE m).trans ?_
    nth_rw 1 [← ENNReal.ofReal_toReal hCE]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Real.exp_le_exp.2
    have hh : Y ≤ ((3 : ℝ) ^ m) ^ sE :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hsE'
    linarith only [mul_le_mul_of_nonneg_left hh hcE.le]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hFest hEest).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcoeff : 0 ≤ (2 + 2 * C₂.toReal + (27 : ℝ) ^ d) * K₀ := by positivity
  have hFexp : Real.exp (-(b / 2) * Y) ≤ Real.exp (-c₀ * Y) := by
    apply Real.exp_le_exp.2
    have h := mul_le_mul_of_nonneg_right (min_le_left (b / 2) cE) hY0
    linarith only [h]
  have hEexp : Real.exp (-cE * Y) ≤ Real.exp (-c₀ * Y) := by
    apply Real.exp_le_exp.2
    have h := mul_le_mul_of_nonneg_right (min_le_right (b / 2) cE) hY0
    linarith only [h]
  have hFl := mul_le_mul_of_nonneg_left hFexp hcoeff
  have hEl := mul_le_mul_of_nonneg_left hEexp (show 0 ≤ CE.toReal from ENNReal.toReal_nonneg)
  change _ ≤ (K₁ + Real.exp (c₀ * 3 ^ 24)) * Real.exp (-c₀ * Y)
  calc
    _ ≤ (2 + 2 * C₂.toReal + (27 : ℝ) ^ d) * K₀ * Real.exp (-c₀ * Y) +
        CE.toReal * Real.exp (-c₀ * Y) := add_le_add hFl hEl
    _ = K₁ * Real.exp (-c₀ * Y) := by dsimp [K₁]; ring
    _ ≤ (K₁ + Real.exp (c₀ * 3 ^ 24)) * Real.exp (-c₀ * Y) :=
      mul_le_mul_of_nonneg_right
        (show K₁ ≤ K₁ + Real.exp (c₀ * 3 ^ 24) from le_add_of_nonneg_right (Real.exp_pos _).le)
        (Real.exp_pos _).le

end Rigidity.Percolation
