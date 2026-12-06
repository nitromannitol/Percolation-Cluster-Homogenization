import PercolationClusterHomogenization.Proofs.Conductance.SwitchLocProbEnv
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessMuEnv
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeOmega
import PercolationClusterHomogenization.Proofs.Conductance.OneVarEstEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralWeakConvOrigin

/-!
# Lemma 5.7 with conductances for the cube centred at the origin

The weighted version of `Proofs/Cluster/GeneralWeakConvOrigin.lean`: for `d ≥ 2`, `n ≥ 8d` and the
spatial average `envCubeMuGradAvg` (`FlatnessMuEnv.lean`), the variance of the spatial average on
`□_n` under the environment law is at most `C |q|² (τ_n + 3^{-n/4})`
(`exists_variance_envCubeMuGradAvg_origin_le`), hence display (5.25) for `□_n`
(`exists_lintegral_envCubeMuGradAvg_origin_le`), the mean being `(ā_{□_n}⁻¹ q)_j`
(`integral_envCubeMuGradAvg_origin`, display (5.23) of `FiniteVolumeOmega.lean`).

The proof is the unit one, with the weighted inputs: display (5.30)
(`exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env`), display (5.31)
(`exists_lintegral_sq_sub_envSwitchLoc_le`) and the independence of the local versions
(`indepFun_envSwitchLoc`). The deterministic bound of the spatial average carries the factor `λ⁻¹`
(`abs_envCubeMuGradAvg_le`), as does the clamp level of the local versions; the constant `C` of the
variance depends on `λ` through those of the inputs. The helper lemmas of the unit file
(`integral_le_of_lintegral_le_ofReal`, `exists_ne_of_two_le`, `sum_abs_sq_le`,
`card_subcubesAt_originCube_general`, `originCube_mem_subcubesAt`) are reused.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The spatial average as the pairing of the constant field `e_j`. -/
theorem envCubeMuGradAvg_eq_latticeEdgePairing (a : Environment d lam) (V : TriadicCube d)
    (q : Fin d → ℝ) (j : Fin d) :
    envCubeMuGradAvg a V q j = latticeEdgePairing V.toIntegerCube.vertices
      (fun _ => (Pi.single j 1 : Fin d → ℝ))
      (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
        (partitionAnchor (openEdges a) x)) / V.latticeVolume := by
  rw [envCubeMuGradAvg, cubeCoarsePairing_eq_latticeEdgePairing]

/-- The pairing of a fixed field over a subset `D` of `U` with the coarsened gradient of the
weighted minimizer of `μ(U, q)` is measurable. -/
theorem measurable_latticeEdgePairing_envCubeMuMinimizer (hd : 0 < d) {U : TriadicCube d}
    {D : Finset (Vertex d)} (hDU : D ⊆ U.toIntegerCube.vertices) (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) :
    Measurable fun a : Environment d lam => latticeEdgePairing D g
      (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
        (partitionAnchor (openEdges a) x)) := by
  unfold latticeEdgePairing
  refine Finset.measurable_sum _ fun x hx => Finset.measurable_sum _ fun i _ => ?_
  by_cases hxi : x + unit i ∈ D
  · simp only [hxi, if_true]
    exact (measurable_envCubeMuMinimizer_edge hd U q (hDU hx) (hDU hxi)).const_mul _
  · simp only [hxi, if_false]
    exact measurable_const

/-- The gradient average of the minimizer of `μ` is measurable in the environment. -/
theorem measurable_envCubeMuGradAvg (hd : 0 < d) (V : TriadicCube d) (q : Fin d → ℝ)
    (j : Fin d) : Measurable fun a : Environment d lam => envCubeMuGradAvg a V q j := by
  simp only [envCubeMuGradAvg_eq_latticeEdgePairing]
  exact (measurable_latticeEdgePairing_envCubeMuMinimizer hd subset_rfl _ q).div_const _

/-- **A deterministic bound for the spatial average**, with the factor `λ⁻¹`. -/
theorem abs_envCubeMuGradAvg_le (hd : 0 < d) (a : Environment d lam) (V : TriadicCube d)
    (q : Fin d → ℝ) (j : Fin d) :
    |envCubeMuGradAvg a V q j| ≤ 2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 *
      ((3 : ℝ) ^ V.scale) ^ (2 * d - 1) * 1 * ∑ i, |q i| := by
  rw [envCubeMuGradAvg_eq_latticeEdgePairing]
  exact abs_envSubcubePairing_le hd V q (fun _ k => abs_single_apply_le_one j k) a

/-- **The mean of the spatial average on `□_n`** (display (5.23), with conductances). -/
theorem integral_envCubeMuGradAvg_origin [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (q : Fin d → ℝ) (j : Fin d) :
    ∫ a, envCubeMuGradAvg a ⟨n, 0⟩ q j ∂(environmentLaw d lam P₀ h.carried) =
      (envCubeAhomInvFinite h n *ᵥ q) j := by
  have h5 := integral_cubeCoarsePairing_envCubeMuMinimizer h n q (Pi.single j 1)
  have hfun : (fun a : Environment d lam => envCubeMuGradAvg a ⟨n, 0⟩ q j) = fun a =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d)
      then cubeCoarsePairing (openEdges a) ⟨n, 0⟩ (Pi.single j 1) (envCubeMuMinimizer a ⟨n, 0⟩ q) /
        (⟨n, 0⟩ : TriadicCube d).latticeVolume else 0 := by
    funext a
    rw [envCubeMuGradAvg]
    split_ifs with hω
    · rfl
    · rw [envCubeMuMinimizer, dif_neg fun h => hω ⟨h.2.1, h.2.2⟩, map_zero, zero_div]
  rw [hfun, h5]
  simp [Pi.single_apply]

/-- **The variance of the spatial average on `□_n`, uniformly** (Lemma 5.7): `C` is chosen before
`P₀`. -/
theorem exists_variance_envCubeMuGradAvg_origin_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n : ℕ, 8 * d ≤ n → ∀ (q : Fin d → ℝ) (j : Fin d),
      variance (fun a => envCubeMuGradAvg a ⟨n, 0⟩ q j) (environmentLaw d lam P₀ h.carried) ≤
        C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4)) := by
  have hd0 : 0 < d := by omega
  have hl : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C₃, hC₃, h530⟩ := exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env_unif hd hpc
  obtain ⟨C₄, hC₄, h531⟩ := exists_lintegral_sq_sub_envSwitchLoc_le_unif hd hpc
  set N : ℝ := (3 : ℝ) ^ d with hN
  refine ⟨4 * C₃ + (4 * N + 2) * (N * (C₄ * 100 * d)), by positivity, fun P₀ h hp n hn q j => ?_⟩
  subst hp
  have h530 := h530 P₀ h rfl
  have h531 := h531 P₀ h rfl
  obtain ⟨l, hjl⟩ := exists_ne_of_two_le hd j
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set g := cubeSolenoidalField n j l with hgdef
  have hg : ∀ x i, |g x i| ≤ 10 := abs_cubeSolenoidalField_le n j l
  set Q := ∑ i, |q i| with hQdef
  set P := ∑ i, q i ^ 2 with hPdef
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQP : Q ^ 2 ≤ d * P := sum_abs_sq_le q
  set τx := envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4) with hτx
  have hτ0 := envCubeTau_nonneg h n
  have hx0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(n : ℝ) / 4) := by positivity
  have hτx0 : 0 ≤ τx := add_nonneg hτ0 hx0
  have hxτ : (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ τx := by rw [hτx]; linarith
  set s := (⟨n + 1, 0⟩ : TriadicCube d).subcubesAt n with hs
  have hscale : ∀ V ∈ s, V.scale = n := fun V hV => TriadicCube.scale_of_mem_subcubesAt hV
  have hvolV : ∀ V ∈ s, V.latticeVolume = ((3 : ℝ) ^ n) ^ d := fun V hV => by
    rw [TriadicCube.latticeVolume, hscale V hV]
  have hi₀ : (⟨n, 0⟩ : TriadicCube d) ∈ s := originCube_mem_subcubesAt n
  set M := 2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ n) ^ (2 * d - 1) * 10 *
      Q with hMdef
  have hM0 : 0 ≤ M := by positivity
  set k := n / (8 * d) with hk
  -- the variables
  set X : TriadicCube d → Environment d lam → ℝ := fun V => if V ∈ s then fun a =>
    latticeEdgePairing V.toIntegerCube.vertices g
      (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor (openEdges
          a) x)) / ((3 : ℝ) ^ n) ^ d
    else fun _ => 0 with hXdef
  set Y : TriadicCube d → Environment d lam → ℝ := fun V => if V ∈ s then
    envSwitchLoc k V g q M else fun _ => 0 with hYdef
  have hXm : ∀ V, Measurable (X V) := by
    intro V
    simp only [hXdef]
    split_ifs
    · exact (measurable_latticeEdgePairing_envCubeMuMinimizer hd0 subset_rfl g q).div_const _
    · exact measurable_const
  have hYm : ∀ V, Measurable (Y V) := by
    intro V
    simp only [hYdef]
    split_ifs
    · exact measurable_envSwitchLoc _ _ _ _ _
    · exact measurable_const
  have hXb : ∀ V a, |X V a| ≤ M := by
    intro V a
    simp only [hXdef]
    split_ifs with hV
    · have := abs_envSubcubePairing_le hd0 V q hg a
      rwa [hvolV V hV, hscale V hV] at this
    · simpa using hM0
  have hYb : ∀ V a, |Y V a| ≤ M := by
    intro V a
    simp only [hYdef]
    split_ifs with hV
    · exact abs_envSwitchLoc_le g q hM0 a
    · simpa using hM0
  have hind : Set.Pairwise ↑s fun V W => IndepFun (Y V) (Y W) μ := by
    intro V hV W hW hVW
    have hV := Finset.mem_coe.1 hV
    have hW := Finset.mem_coe.1 hW
    have hV' : Y V = envSwitchLoc k V g q M := by simp only [hYdef, if_pos hV]
    have hW' : Y W = envSwitchLoc k W g q M := by simp only [hYdef, if_pos hW]
    rw [hV', hW']
    refine indepFun_envSwitchLoc h.carried ?_ g g q M
    refine Set.disjoint_left.2 fun x hxV hxW => hVW ?_
    exact TriadicCube.eq_of_mem_of_scale_eq (by rw [hscale V hV, hscale W hW]) hxV hxW
  have hvar := variance_le_of_pairwise_indep (μ := μ) s hi₀ X Y hXm hYm hXb hYb hind
  -- the first term: display (5.30)
  have hsum : ∫ a, (∑ V ∈ s, X V a) ^ 2 ∂μ ≤ C₃ * P * τx := by
    have h := h530 n (by omega) q j l hjl
    have hfun : ∀ a, (∑ V ∈ s, X V a) = ∑ V ∈ s, latticeEdgePairing V.toIntegerCube.vertices g
        (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor (openEdges
            a) x)) /
          ((3 : ℝ) ^ n) ^ d := fun a =>
      Finset.sum_congr rfl fun V hV => by simp only [hXdef, if_pos hV]
    simp only [hfun]
    refine integral_le_of_lintegral_le_ofReal (fun a => sq_nonneg _)
      ((Finset.measurable_sum s fun V _ =>
        (measurable_latticeEdgePairing_envCubeMuMinimizer hd0 subset_rfl g q).div_const
            _).pow_const 2)
      (by positivity) h
  -- the second term: display (5.31)
  have hloc : ∀ V ∈ s, ∫ a, (X V a - Y V a) ^ 2 ∂μ ≤ C₄ * 100 * d * P * τx := by
    intro V hV
    have h := h531 V (by rw [hscale V hV]; exact hn) q g 10 hg
    rw [hscale V hV] at h
    have hfun : ∀ a, X V a - Y V a = latticeEdgePairing V.toIntegerCube.vertices g
        (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor (openEdges
            a) x)) /
          V.latticeVolume - envSwitchLoc k V g q M a :=
      fun a => by simp only [hXdef, hYdef, if_pos hV, hvolV V hV]
    simp only [hfun]
    refine integral_le_of_lintegral_le_ofReal (fun a => sq_nonneg _)
      (((measurable_latticeEdgePairing_envCubeMuMinimizer hd0 subset_rfl g q).div_const _).sub
        (measurable_envSwitchLoc _ _ _ _ _) |>.pow_const 2) (by positivity) ?_
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : C₄ * 10 ^ 2 * Q ^ 2 * (3 : ℝ) ^ (-(n : ℝ) / 4) ≤
        C₄ * 10 ^ 2 * (d * P) * (3 : ℝ) ^ (-(n : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQP (by positivity)) hx0
    have h2 : C₄ * 10 ^ 2 * (d * P) * (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ C₄ * 10 ^ 2 * (d * P) * τx :=
      mul_le_mul_of_nonneg_left hxτ (by positivity)
    nlinarith
  have hcard : (s.card : ℝ) = N := card_subcubesAt_originCube_general n
  have hsum2 : ∑ V ∈ s, ∫ a, (X V a - Y V a) ^ 2 ∂μ ≤ N * (C₄ * 100 * d * P * τx) := by
    refine (Finset.sum_le_sum hloc).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hX0 : X ⟨n, 0⟩ = fun a => envCubeMuGradAvg a ⟨n, 0⟩ q j := by
    funext a
    simp only [hXdef, if_pos hi₀]
    rw [latticeEdgePairing_cubeSolenoidalField_origin n hjl, envCubeMuGradAvg_eq_latticeEdgePairing]
    rfl
  rw [hX0] at hvar
  refine hvar.trans ?_
  rw [hcard]
  have hN0 : 0 ≤ N := by positivity
  have e1 : (4 * C₃ + (4 * N + 2) * (N * (C₄ * 100 * d))) * P * τx =
      4 * (C₃ * P * τx) + (4 * N + 2) * (N * (C₄ * 100 * d * P * τx)) := by ring
  rw [e1]
  have h38 := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ 4 * N + 2)
  linarith

/-- **The variance of the spatial average on `□_n`** (proof of Lemma 5.7, conclusion, every
dimension `d ≥ 2`), for `n ≥ 8d`. -/
theorem exists_variance_envCubeMuGradAvg_origin_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 8 * d ≤ n → ∀ (q : Fin d → ℝ) (j : Fin d),
      variance (fun a => envCubeMuGradAvg a ⟨n, 0⟩ q j) (environmentLaw d lam P₀ h.carried) ≤
        C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4)) := by
  obtain ⟨C, hC, H⟩ :=
    exists_variance_envCubeMuGradAvg_origin_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

/-- **Display (5.25) for `□_n`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeMuGradAvg_origin_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n : ℕ, 8 * d ≤ n → ∀ q : Fin d → ℝ,
      ∫⁻ a, ENNReal.ofReal (∑ j : Fin d,
          (envCubeMuGradAvg a ⟨n, 0⟩ q j - (envCubeAhomInvFinite h n *ᵥ q) j) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4))) := by
  have hd0 : 0 < d := by omega
  have hl : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C, hC, hvar⟩ := exists_variance_envCubeMuGradAvg_origin_le_unif hd hpc
  refine ⟨d * C, by positivity, fun P₀ h hp n hn q => ?_⟩
  subst hp
  have hvar := hvar P₀ h rfl
  set μ := environmentLaw d lam P₀ h.carried with hμ
  have hm : ∀ j, Measurable (fun a : Environment d lam => envCubeMuGradAvg a ⟨n, 0⟩ q j) :=
    fun j => measurable_envCubeMuGradAvg hd0 _ q j
  have hint : ∀ j, Integrable (fun a : Environment d lam =>
      (envCubeMuGradAvg a ⟨n, 0⟩ q j - (envCubeAhomInvFinite h n *ᵥ q) j) ^ 2) μ := by
    intro j
    have hb := fun a : Environment d lam =>
      abs_envCubeMuGradAvg_le hd0 a (⟨n, 0⟩ : TriadicCube d) q j
    set B := 2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ n) ^ (2 * d - 1) * 1 *
        ∑ i, |q i|
    refine Integrable.of_bound ((((hm j).sub measurable_const).pow_const 2).aestronglyMeasurable)
      ((B + |(envCubeAhomInvFinite h n *ᵥ q) j|) ^ 2) (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub (envCubeMuGradAvg a ⟨n, 0⟩ q j) _).trans (add_le_add (hb a) le_rfl)) 2
  have hvj : ∀ j, ∫ a, (envCubeMuGradAvg a ⟨n, 0⟩ q j - (envCubeAhomInvFinite h n *ᵥ q) j) ^ 2 ∂μ ≤
      C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4)) := by
    intro j
    have := hvar n hn q j
    rw [variance_eq_integral (hm j).aemeasurable, integral_envCubeMuGradAvg_origin h] at this
    exact this
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => hint j)
    (ae_of_all _ fun a => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_finsetSum _ fun j _ => hint j]
  calc ∑ j : Fin d, ∫ a, (envCubeMuGradAvg a ⟨n, 0⟩ q j - (envCubeAhomInvFinite h n *ᵥ q) j) ^ 2 ∂μ
      ≤ ∑ _j : Fin d, C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
        Finset.sum_le_sum fun j _ => hvj j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Display (5.25) for `□_n`** (every dimension `d ≥ 2`), `n ≥ 8d`. -/
theorem exists_lintegral_envCubeMuGradAvg_origin_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 8 * d ≤ n → ∀ q : Fin d → ℝ,
      ∫⁻ a, ENNReal.ofReal (∑ j : Fin d,
          (envCubeMuGradAvg a ⟨n, 0⟩ q j - (envCubeAhomInvFinite h n *ᵥ q) j) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * (envCubeTau h n + (3 : ℝ) ^ (-(n : ℝ) / 4))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeMuGradAvg_origin_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
