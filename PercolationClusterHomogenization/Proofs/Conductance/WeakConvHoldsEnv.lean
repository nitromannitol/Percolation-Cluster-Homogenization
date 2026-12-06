import PercolationClusterHomogenization.Proofs.Conductance.WeakConvOriginEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuStationary
import PercolationClusterHomogenization.Proofs.Cluster.GeneralWeakConvHolds

/-!
# Lemma 5.7 of Armstrong and Dario with conductances

The weighted version of `Proofs/Cluster/GeneralWeakConvHolds.lean`: for `d ≥ 2` and `p > p_c(d)`
there is `C` such that for every triadic cube `V` of scale `n` and every slope `q`,

`E[∑_j (|V|⁻¹ ⟨e_j, ∇[u(·, V, q)]_𝒫⟩_V - (ā_{□_n}⁻¹ q)_j)²] ≤ C |q|² (τ_n + 3^{-n/4})`

(`exists_lintegral_envCubeMuGradAvg_sub_le`), the expectation being under the environment law, the
spatial average `envCubeMuGradAvg`, the matrix `envCubeAhomInvFinite` and `τ_n = envCubeTau h n`.
The proof is the unit one. The cube `□_n` at the origin is
`exists_lintegral_envCubeMuGradAvg_origin_le`; for every cube `V` of scale `n` the spatial average
at `a` equals the one on `□_n` at the environment translated by minus the centre of `V`, on the
stationary good event
(`envCubeMuGradAvg_eq_atOrigin_of_good`), whose complement has probability at most `C exp(-c 3ⁿ)`
(`exists_measure_not_envCubeStatGood_le`); the translation preserves the environment law. The
deterministic bound of the spatial average and of its mean carries the factor `λ⁻¹`
(`abs_envCubeMuGradAvg_le`), and enters the constants `C₁, C₂` of the final bound through
`B ≤ 16 d³ λ⁻² K⁴ 3^{(4d-2)n} |q|₁²`.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Translation of the spatial average.** On the event that the partition agrees with the capped
partition on `V` at `b` and on the translated cube at the translated environment, the spatial
average moves with the translation. -/
theorem envCubeMuGradAvg_shift_eq_of_good (hd : 0 < d) {V : TriadicCube d} {z : Vertex d}
    (hz : ∀ i, V.side ∣ z i) {b : Environment d lam} (hb : CubeLocalGood (openEdges b) V)
    (hb' : CubeLocalGood (openEdges (envTranslation z b)) (V.shift z)) (q : Fin d → ℝ)
    (j : Fin d) :
    envCubeMuGradAvg (envTranslation z b) (V.shift z) q j = envCubeMuGradAvg b V q j := by
  have hz' : ∀ i, (3 : ℤ) ^ V.scale ∣ z i := hz
  have hO : openEdges (envTranslation z b) = configurationTranslation z (openEdges b) := rfl
  have hpart : ∀ x ∈ V.vertices, partitionCube (configurationTranslation z (openEdges b)) (x + z) =
      (partitionCube (openEdges b) x).shift z := by
    intro x hx
    rw [hO] at hb'
    rw [partitionCube_eq_cappedCube hb' ((TriadicCube.add_mem_shift_iff hz x).2 hx),
      partitionCube_eq_cappedCube hb hx]
    exact cappedCube_goodCubes_translation hz' (openEdges b) x
  by_cases hres : PartitionResolved (openEdges b) V
  · have hres' := (partitionResolved_shift_iff hz hpart).2 hres
    have hres'' : PartitionResolved (openEdges (envTranslation z b)) (V.shift z) := by
      rw [hO]
      exact hres'
    rw [envCubeMuGradAvg, envCubeMuGradAvg,
        cubeCoarsePairing_envCubeMuMinimizer_div hd hb'.1 hres'',
      cubeCoarsePairing_envCubeMuMinimizer_div hd hb.1 hres,
      envCubeMu_envTranslation_of_partition b hres hz hpart,
      envCubeMu_envTranslation_of_partition b hres hz hpart,
      envCubeMu_envTranslation_of_partition b hres hz hpart]
  · have hres' : ¬ PartitionResolved (openEdges (envTranslation z b)) (V.shift z) := by
      rw [hO]
      exact fun h => hres ((partitionResolved_shift_iff hz hpart).1 h)
    have h0 : envCubeMuMinimizer b V q = 0 := by
      rw [envCubeMuMinimizer, dif_neg fun h => hres h.2.2]
    have h0' : envCubeMuMinimizer (envTranslation z b) (V.shift z) q = 0 := by
      rw [envCubeMuMinimizer, dif_neg fun h => hres' h.2.2]
    rw [envCubeMuGradAvg, envCubeMuGradAvg, h0, h0', map_zero, map_zero, zero_div, zero_div]

/-- On the stationary good event, the spatial average on `V` is the spatial average on the cube at
the origin at the environment translated by minus the centre of `V`. -/
theorem envCubeMuGradAvg_eq_atOrigin_of_good (hd : 0 < d) {V : TriadicCube d}
    {a : Environment d lam} (h : CubeStatGood (openEdges a) V) (q : Fin d → ℝ) (j : Fin d) :
    envCubeMuGradAvg a V q j =
      envCubeMuGradAvg (envTranslation (-V.center) a) V.atOrigin q j := by
  have e1 : envTranslation V.center (envTranslation (-V.center) a) = a :=
    envTranslation_envTranslation_neg V.center a
  have h2 : CubeLocalGood (openEdges (envTranslation V.center
      (envTranslation (-V.center) a))) (V.atOrigin.shift V.center) := by
    rw [e1, V.atOrigin_shift_center]
    exact h.1
  have h3 := envCubeMuGradAvg_shift_eq_of_good hd V.atOrigin_side_dvd_center
    (b := envTranslation (-V.center) a) h.2 h2 q j
  rw [e1, V.atOrigin_shift_center] at h3
  exact h3

/-- The quantity of display (5.25). -/
noncomputable def envCubeWeakConvError [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (V : TriadicCube d)
    (q : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h V.scale *ᵥ q) j) ^ 2

/-- The weak convergence error is measurable in the environment. -/
theorem measurable_envCubeWeakConvError [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (hd : 0 < d) (h : SourceAssumptions d lam P₀) (V : TriadicCube d) (q : Fin d → ℝ) :
    Measurable fun a : Environment d lam => envCubeWeakConvError h a V q :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_envCubeMuGradAvg hd V q j).sub measurable_const).pow_const 2

/-- **The mean is bounded like the spatial average**:
`|(ā_{□_n}⁻¹ q)_j| ≤ 2d λ⁻¹ K² 3^{(2d-1)n} |q|₁`. -/
theorem abs_envCubeAhomInvFinite_mulVec_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (q : Fin d → ℝ) (j : Fin d) :
    |(envCubeAhomInvFinite h n *ᵥ q) j| ≤
      2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ n) ^ (2 * d - 1) * 1 *
        ∑ i, |q i| := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set B := 2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ n) ^ (2 * d - 1) * 1 *
    ∑ i, |q i|
  have hb : ∀ a : Environment d lam, |envCubeMuGradAvg a ⟨n, 0⟩ q j| ≤ B := fun a =>
    abs_envCubeMuGradAvg_le hd0 a (⟨n, 0⟩ : TriadicCube d) q j
  have hint : Integrable (fun a => envCubeMuGradAvg a ⟨n, 0⟩ q j)
      (environmentLaw d lam P₀ h.carried) :=
    Integrable.of_bound (measurable_envCubeMuGradAvg hd0 _ q j).aestronglyMeasurable B
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hb a)
  rw [← integral_envCubeMuGradAvg_origin h]
  calc |∫ a, envCubeMuGradAvg a ⟨n, 0⟩ q j ∂(environmentLaw d lam P₀ h.carried)|
      ≤ ∫ a, |envCubeMuGradAvg a ⟨n, 0⟩ q j| ∂(environmentLaw d lam P₀ h.carried) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _a, B ∂(environmentLaw d lam P₀ h.carried) :=
        integral_mono hint.abs (integrable_const B) fun a => hb a
    _ = B := by simp

/-- **A deterministic bound for the quantity of display (5.25).** -/
theorem envCubeWeakConvError_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (a : Environment d lam) (V : TriadicCube d)
    (q : Fin d → ℝ) :
    envCubeWeakConvError h a V q ≤
      4 * d * (2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 *
        ((3 : ℝ) ^ V.scale) ^ (2 * d - 1) * 1 * ∑ i, |q i|) ^ 2 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set B := 2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ V.scale) ^ (2 * d - 1) * 1 *
    ∑ i, |q i|
  have hterm : ∀ j : Fin d,
      (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h V.scale *ᵥ q) j) ^ 2 ≤ 4 * B ^ 2 := by
    intro j
    have h1 := abs_envCubeMuGradAvg_le hd0 a V q j
    have h2 := abs_envCubeAhomInvFinite_mulVec_le h V.scale q j
    have h3 : |envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h V.scale *ᵥ q) j| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith)
    rw [← sq_abs]
    calc _ ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = 4 * B ^ 2 := by ring
  unfold envCubeWeakConvError
  calc _ ≤ ∑ _j : Fin d, 4 * B ^ 2 := Finset.sum_le_sum fun j _ => hterm j
    _ = 4 * d * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Transfer to every cube.** The expectation of the quantity of display (5.25) on a cube `V`
exceeds that on the cube of the same scale at the origin by at most the deterministic bound times
the probability of the failure of the stationary good event. -/
theorem lintegral_envCubeWeakConvError_le_atOrigin [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (V : TriadicCube d) (q : Fin d → ℝ) :
    ∫⁻ a, ENNReal.ofReal (envCubeWeakConvError h a V q) ∂(environmentLaw d lam P₀ h.carried) ≤
      ∫⁻ a, ENNReal.ofReal (envCubeWeakConvError h a V.atOrigin q)
          ∂(environmentLaw d lam P₀ h.carried) +
        ENNReal.ofReal (4 * d * (2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 *
          ((3 : ℝ) ^ V.scale) ^ (2 * d - 1) * 1 * ∑ i, |q i|) ^ 2) *
          environmentLaw d lam P₀ h.carried {a | ¬ CubeStatGood (openEdges a) V} := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hB : MeasurableSet {a : Environment d lam | ¬ CubeStatGood (openEdges a) V} :=
    (measurable_openEdges (measurableSet_cubeStatGood V)).compl
  have hscale : V.atOrigin.scale = V.scale := rfl
  refine (lintegral_le_lintegral_add_of_le_off (environmentLaw d lam P₀ h.carried) hB
    (g := fun a => ENNReal.ofReal (envCubeWeakConvError h (envTranslation (-V.center) a)
      V.atOrigin q))
    (fun a => ENNReal.ofReal_le_ofReal (envCubeWeakConvError_le h a V q))
    (fun a ha => ?_)).trans (le_of_eq ?_)
  · have hgood : CubeStatGood (openEdges a) V := by
      simp only [Set.mem_setOf_eq, not_not] at ha
      exact ha
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold envCubeWeakConvError
    rw [hscale]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [envCubeMuGradAvg_eq_atOrigin_of_good hd0 hgood q j]
  · congr 1
    exact (measurePreserving_envTranslation h.carried (-V.center)).lintegral_comp
      ((measurable_envCubeWeakConvError hd0 h _ q).ennreal_ofReal)

/-- **Lemma 5.7 of Armstrong and Dario, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeMuGradAvg_sub_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (V : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (∑ j : Fin d,
          (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h V.scale *ᵥ q) j) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) *
          (envCubeTau h V.scale + (3 : ℝ) ^ (-(V.scale : ℝ) / 4))) := by
  have hd0 : 0 < d := by omega
  have hl : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C₀, hC₀, horig⟩ := exists_lintegral_envCubeMuGradAvg_origin_le_unif hd hpc
  obtain ⟨Cs, hCs, cs, hcs, hstat⟩ := exists_measure_not_envCubeStatGood_le_unif hd hpc
  obtain ⟨KB, hKB, hKBk⟩ := exists_exp_neg_rpow_le_inv_pow hcs one_pos (4 * d + 1)
  set K₄ := (lam : ℝ)⁻¹ ^ 2 * coarseGradConstant d ^ 4 with hK₄
  set A : ℝ := 16 * d ^ 3 * K₄ * d with hA
  set C₁ : ℝ := A * (2 * Cs.toReal) * KB with hC₁
  set C₂ : ℝ := A * 3 ^ (32 * d ^ 2) * 3 ^ (2 * d) with hC₂
  refine ⟨C₀ + C₁ + C₂, by positivity, fun P₀ h hp V q => ?_⟩
  subst hp
  have horig := horig P₀ h rfl
  have hstat := hstat P₀ h rfl
  set n := V.scale with hn
  set P := ∑ i, q i ^ 2 with hP
  set Q := ∑ i, |q i| with hQ
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hQP : Q ^ 2 ≤ d * P := sum_abs_sq_le q
  set τx := envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4) with hτx
  have hτ0 := envCubeTau_nonneg h n
  have hx0 : (0 : ℝ) < (3 : ℝ) ^ (-(n : ℝ) / 4) := by positivity
  have hxτ : (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ τx := by rw [hτx]; linarith
  set t : ℝ := (3 : ℝ) ^ n with ht
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  set B := 4 * d * (2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * t ^ (2 * d - 1) * 1 *
      Q) ^ 2 with hBdef
  have hBle : B ≤ A * t ^ (4 * d) * P := by
    have e : B = 16 * d ^ 3 * K₄ * (t ^ (2 * d - 1)) ^ 2 * Q ^ 2 := by
      rw [hBdef, hK₄]
      ring
    have ht2 : (t ^ (2 * d - 1)) ^ 2 ≤ t ^ (4 * d) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ht1 (by omega)
    rw [e, hA]
    have h1 : 16 * (d : ℝ) ^ 3 * K₄ * (t ^ (2 * d - 1)) ^ 2 * Q ^ 2 ≤
        16 * d ^ 3 * K₄ * t ^ (4 * d) * (d * P) := by
      have h0 : (0 : ℝ) ≤ 16 * d ^ 3 * K₄ := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht2 h0) hQP (sq_nonneg _) (by positivity)
    linarith
  have hτx0 : 0 ≤ τx := le_trans hx0.le hxτ
  by_cases hbig : 8 * d ≤ n
  · have h0 := horig n hbig q
    have htr := lintegral_envCubeWeakConvError_le_atOrigin h V q
    have hstatV := hstat V
    unfold envCubeWeakConvError at htr
    have hVo : V.atOrigin = ⟨n, 0⟩ := rfl
    rw [hVo] at htr
    refine htr.trans ?_
    refine (add_le_add h0 (mul_le_mul_of_nonneg_left hstatV zero_le)).trans ?_
    have hexp : Real.exp (-cs * t) ≤ KB * (t⁻¹) ^ (4 * d + 1) := by
      have := hKBk n
      rwa [Real.rpow_one] at this
    rw [← ENNReal.ofReal_toReal hCs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbad : B * (2 * Cs.toReal * Real.exp (-cs * t)) ≤ C₁ * P * τx := by
      have hpow : t ^ (4 * d) * (t⁻¹) ^ (4 * d + 1) = t⁻¹ := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
      have htx : t⁻¹ ≤ (3 : ℝ) ^ (-(n : ℝ) / 4) := by
        rw [ht]
        exact inv_three_pow_le_three_rpow n
      calc B * (2 * Cs.toReal * Real.exp (-cs * t))
          ≤ (A * t ^ (4 * d) * P) * (2 * Cs.toReal * (KB * (t⁻¹) ^ (4 * d + 1))) :=
            mul_le_mul hBle (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
              (by positivity)
        _ = C₁ * P * (t ^ (4 * d) * (t⁻¹) ^ (4 * d + 1)) := by rw [hC₁]; ring
        _ = C₁ * P * t⁻¹ := by rw [hpow]
        _ ≤ C₁ * P * τx := mul_le_mul_of_nonneg_left (htx.trans hxτ) (by positivity)
    have e : (C₀ + C₁ + C₂) * P * τx = C₀ * P * τx + C₁ * P * τx + C₂ * P * τx := by ring
    rw [e]
    have hC₂0 : 0 ≤ C₂ * P * τx := by positivity
    have hB0 : (0 : ℝ) ≤ 4 * d * (2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * t ^ (2 * d -
        1) * 1 * Q) ^ 2 :=
      by positivity
    change C₀ * P * τx + B * (2 * Cs.toReal * Real.exp (-cs * (3 : ℝ) ^ n)) ≤ _
    rw [← ht]
    linarith
  · have hsmall : n < 8 * d := not_le.1 hbig
    have hdet : ∀ a, ENNReal.ofReal (∑ j : Fin d,
        (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h V.scale *ᵥ q) j) ^ 2) ≤
            ENNReal.ofReal B :=
      fun a => ENNReal.ofReal_le_ofReal (envCubeWeakConvError_le h a V q)
    refine (lintegral_mono hdet).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht8 : t ^ (4 * d) ≤ 3 ^ (32 * d ^ 2) := by
      rw [ht, ← pow_mul]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have : n * (4 * d) ≤ 8 * d * (4 * d) := Nat.mul_le_mul_right _ hsmall.le
      nlinarith
    have h1x : (1 : ℝ) ≤ 3 ^ (2 * d) * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      apply Real.one_le_rpow (by norm_num)
      have : (n : ℝ) < 8 * d := by exact_mod_cast hsmall
      push_cast
      linarith
    calc B ≤ A * t ^ (4 * d) * P := hBle
      _ ≤ A * 3 ^ (32 * d ^ 2) * P := by gcongr
      _ ≤ A * 3 ^ (32 * d ^ 2) * P * (3 ^ (2 * d) * (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
          le_mul_of_one_le_right (by positivity) h1x
      _ = C₂ * P * (3 : ℝ) ^ (-(n : ℝ) / 4) := by rw [hC₂]; ring
      _ ≤ C₂ * P * τx := mul_le_mul_of_nonneg_left hxτ (by positivity)
      _ ≤ (C₀ + C₁ + C₂) * P * τx := by
          have : 0 ≤ (C₀ + C₁) * P * τx := by positivity
          nlinarith

/-- **Lemma 5.7 of Armstrong and Dario** (display (5.25), every dimension `d ≥ 2`,
`p > p_c(d)`), for every triadic cube `V` of scale `n`:
`E[∑_j (|V|⁻¹ ⟨e_j, ∇[u(·, V, q)]_𝒫⟩_V - (ā_{□_n}⁻¹ q)_j)²] ≤ C |q|² (τ_n + 3^{-n/4})`. -/
theorem exists_lintegral_envCubeMuGradAvg_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ a, ENNReal.ofReal (∑ j : Fin d,
          (envCubeMuGradAvg a V q j - (envCubeAhomInvFinite h V.scale *ᵥ q) j) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) *
          (envCubeTau h V.scale + (3 : ℝ) ^ (-(V.scale : ℝ) / 4))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeMuGradAvg_sub_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
