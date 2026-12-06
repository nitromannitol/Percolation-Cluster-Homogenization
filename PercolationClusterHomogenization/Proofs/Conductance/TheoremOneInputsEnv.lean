import PercolationClusterHomogenization.Proofs.Conductance.ErrorChainUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.IsOsEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMinimalScalesEnv
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralChainBound
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms

/-!
# The inputs of Theorem 1 with conductances

The ingredients of `envCanonicalCubeHomogenizationError_of_inputs` (`TheoremOneEnv.lean`) that are
not specific to its proof:

* the hypothesis forms with constants chosen before the law, `EnvMesoscopicConvergence` (the
  mesoscopic convergence of `μ` and `ν` to `ā⁻¹` and `ā`, for `ā = σ I` with `c ≤ σ ≤ c⁻¹`,
  proved in `envMesoscopicConvergence_of_unif`) and `EnvMinimalScalesUnif` (the minimal
  scales of the partition, proved from the unit statement in `envMinimalScalesUnif_holds`);
* the weighted bound of the error chain `envCube_chain_le`: the weighted chain expression, with the
  Poincaré constant `K₀` and the divisions by `λ`, is exactly the unit expression for the Poincaré
  constant `λ⁻¹ K₀`, so the unit bound `cube_chain_le` applies with `K₀` replaced by `λ⁻¹ K₀`
  (this is the only change of constants);
* the monotone bound `cubeChainBound_le_bar` of the constant `cubeChainBound`, which contains `σ`,
  `max σ 1` and `max σ 1 / σ`, by `cubeChainBoundBar` for `c ≤ σ ≤ c⁻¹`, `S = c⁻¹`;
* the calculus of the bounds `O_s` for the law of the environment with explicit scales:
  `IsOs.mono_scale`, `isOs_const`, `IsOs.max_explicit` (`isOsMaxScale`).
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-! ### The calculus of `IsOs` with explicit scales -/

/-- An `O_s(θ)` bound implies an `O_s(θ')` bound for `θ ≤ θ'`. -/
theorem IsOs.mono_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {s θ θ' : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hθθ' : θ ≤ θ') (hX : Measurable X)
    (h : IsOs μ X s θ) : IsOs μ X s θ' := by
  obtain ⟨hi, hb⟩ := h
  have hmono : ∀ ω, Real.exp (Real.rpow (Max.max (X ω / θ') 0) s) ≤
      Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) := fun ω =>
    Rigidity.Proofs.S2.exp_rpow_max_div_mono hs hθ hθθ'
  have hi' : Integrable (fun ω => Real.exp (Real.rpow (Max.max (X ω / θ') 0) s)) μ := by
    refine Integrable.mono' hi (measurable_exp_rpow_max_div_gen s hX).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hmono ω
  exact ⟨hi', (integral_mono hi' hi hmono).trans hb⟩

/-- A positive constant is `O_s` with an explicit scale. -/
theorem isOs_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) : IsOs μ (fun _ => κ) s (κ * 3 ^ (1 / s)) := by
  have h1 : κ / κ = 1 := div_self hκ.ne'
  refine isOs_of_integral_le hs (by norm_num) ?_ ?_
  · simp only [h1]
    simp
  · simp only [h1]
    simp
    exact Real.exp_one_lt_three.le

/-- The scale of the maximum of two scales with exponents `s`, `s'` and scales `θ`, `θ'`. -/
noncomputable def isOsMaxScale (s s' θ θ' : ℝ) : ℝ :=
  Max.max (θ * 6 ^ (1 / min s s')) (θ' * 6 ^ (1 / min s s')) * 4 ^ (1 / min s s')

/-- The scale `isOsMaxScale` is positive. -/
theorem isOsMaxScale_pos {s s' θ θ' : ℝ} (hθ : 0 < θ) :
    0 < isOsMaxScale s s' θ θ' := by
  unfold isOsMaxScale
  positivity

/-- The maximum of two scales with stretched exponential moments, with the explicit scale. -/
theorem IsOs.max_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {s s' θ θ' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hθ : 0 < θ) (hθ' : 0 < θ') (hX : Measurable X) (hY : Measurable Y) (h : IsOs μ X s θ)
    (h' : IsOs μ Y s' θ') :
    IsOs μ (fun ω => Max.max (X ω) (Y ω)) (min s s') (isOsMaxScale s s' θ θ') :=
  IsOs.max (lt_min hs hs') (by positivity) (by positivity) hX hY
    (IsOs.mono_exponent (lt_min hs hs') (min_le_left _ _) hX h)
    (IsOs.mono_exponent (lt_min hs hs') (min_le_right _ _) hY h')

/-! ### The bound of the error chain -/

/-- **The bound of the weighted error chain**: the weighted chain expression is the unit one with
the Poincaré constant `λ⁻¹ K₀`, so it is at most `cubeChainBound` for `λ⁻¹ K₀`. -/
theorem envCube_chain_le {d : ℕ} (hd : 1 ≤ d)
    {σ ε γ t E A2 At c₀ M S2 St K₀ C₃ CA l : ℝ} {m k k₀ : ℕ} (hl : 0 < l) (hσ : 0 < σ)
    (ht : 2 < t) (hγ0 : 0 < γ) (hγt : γ * (t / (t - 2)) < 1) (hE : 0 ≤ E) (hA2 : 0 ≤ A2)
    (hAt : 0 ≤ At) (hM : 0 ≤ M) (hK₀ : 0 ≤ K₀) (hC₃ : 0 ≤ C₃) (hCA : 0 ≤ CA)
    (hc₀ : c₀ ≤ 1 / 2) (hc₀t : c₀ ≤ 4 * (1 - 2 / t)) (hc₀γ : c₀ ≤ 4 * γ) (hkm : 8 * k ≤ m + 7)
    (hε : ε ≤ E * ((3 : ℝ) ^ k) ^ (-c₀)) (hS20 : 0 ≤ S2)
    (hS2 : S2 ≤ ((3 : ℝ) ^ m) ^ d * (A2 * M ^ 2)) (hSt0 : 0 ≤ St)
    (hSt : St / ((3 : ℝ) ^ m) ^ d ≤ At * M ^ t) :
    2 * (cubeChainP d K₀ m k₀ * ((cubeChainDeltaOne d σ ε t m k S2 St +
        envChainDeltaTwo d σ l ε γ t K₀ CA m k k₀ S2 St) / l)) +
        2 * envChainDeltaThree d σ l K₀ C₃ k k₀ S2 ≤
      cubeChainBound d σ E γ t A2 At (l⁻¹ * K₀) C₃ CA *
        ((((3 : ℝ) ^ k₀) ^ (3 * d)) ^ 2 *
          (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2 * ((3 : ℝ) ^ k) ^ (-c₀))) := by
  have hK₀' : 0 ≤ l⁻¹ * K₀ := mul_nonneg (inv_nonneg.2 hl.le) hK₀
  have h := cube_chain_le hd (k₀ := k₀) (K₀ := l⁻¹ * K₀) (C₃ := C₃) (CA := CA) hσ ht hγ0 hγt hE
    hA2 hAt hM hK₀' hC₃ hCA hc₀ hc₀t hc₀γ hkm hε hS20 hS2 hSt0 hSt
  have e2 : envChainDeltaTwo d σ l ε γ t K₀ CA m k k₀ S2 St =
      cubeChainDeltaTwo d σ ε γ t (l⁻¹ * K₀) CA m k k₀ S2 St := by
    simp only [envChainDeltaTwo, envChainDeltaTwoWithPoincare, cubeChainDeltaTwo,
      cubeChainDeltaTwoWithPoincare, cubeChainPT]
    ring
  have e3 : envChainDeltaThree d σ l K₀ C₃ k k₀ S2 =
      cubeChainDeltaThree d σ (l⁻¹ * K₀) C₃ k k₀ S2 := by
    simp only [envChainDeltaThree, envChainDeltaThreeWithPoincare, cubeChainDeltaThree,
      cubeChainDeltaThreeWithPoincare, cubeChainPT]
    ring
  have eP : cubeChainP d (l⁻¹ * K₀) m k₀ = l⁻¹ * cubeChainP d K₀ m k₀ := by
    unfold cubeChainP
    ring
  rw [e2, e3]
  refine le_trans (le_of_eq ?_) h
  rw [eP]
  ring

/-! ### The monotone bound of the constant of the chain -/

/-- The bound of the error chain with `σ`, `max σ 1` and `max σ 1 / σ` replaced by `S`. -/
noncomputable def cubeChainBoundBar (d : ℕ) (S E γ t K₀ CA A2 At C₃ : ℝ) : ℝ :=
  45 * K₀ * ((2 * (E * S ^ 2 + (2 * d + 2) * S) * A2 + 2 * S * A2 +
    S * (6 * d * 3 ^ 7) ^ (1 - 2 / t) *
      ((d : ℝ) ^ (t / 2 - 1) * (1 + 3 ^ (t - 1) * (1 + 2 ^ t + (d : ℝ) ^ t)) * At) ^ (2 / t)) +
    (6 * (E + 4 * d) * A2 + 9 * d * S * (10 * d * (1 + d) * 2 ^ d * S + 1) * A2 +
      6 * S * (d * (90 * K₀ + CA)) * A2 +
      (2 + 3 * S) * (2 * (S * (20 * d * 3 ^ 7) ^ (1 - 2 / t) *
          ((d : ℝ) ^ (t / 2 - 1) * At) ^ (2 / t)) +
        88 * S * Real.exp (γ + 4 * γ ^ 2) *
          ((2 * (d : ℝ)) ^ (t / (t - 2)) / (1 - γ * (t / (t - 2)))) ^ (1 - 2 / t) *
          (10 * 3 ^ 7) ^ γ * ((d : ℝ) ^ (t / 2 - 1) * At) ^ (2 / t)))) +
    2 * 3 ^ 14 * (180 * K₀ + 2 * C₃) * A2

/-- The chain bound `cubeChainBound` is at most the simplified `cubeChainBoundBar`. -/
theorem cubeChainBound_le_bar {d : ℕ} {σ S E γ t A2 At K₀ C₃ CA : ℝ} (hσ : 0 < σ) (hσS : σ ≤ S)
    (h1S : 1 ≤ S) (hSσ : 1 / σ ≤ S) (hγt : γ * (t / (t - 2)) < 1) (hE : 0 ≤ E) (hA2 : 0 ≤ A2)
    (hAt : 0 ≤ At) (hK₀ : 0 ≤ K₀) (hCA : 0 ≤ CA) :
    cubeChainBound d σ E γ t A2 At K₀ C₃ CA ≤ cubeChainBoundBar d S E γ t K₀ CA A2 At C₃ := by
  have hWb : 0 ≤ (2 * (d : ℝ)) ^ (t / (t - 2)) / (1 - γ * (t / (t - 2))) :=
    div_nonneg (by positivity) (by linarith)
  have hW : 0 ≤ ((2 * (d : ℝ)) ^ (t / (t - 2)) / (1 - γ * (t / (t - 2)))) ^ (1 - 2 / t) :=
    Real.rpow_nonneg hWb _
  have hmx : max σ 1 ≤ S := max_le hσS h1S
  have hmx1 : 1 ≤ max σ 1 := le_max_right _ _
  have hq : max σ 1 / σ ≤ S := by
    rcases le_total σ 1 with h | h
    · rw [max_eq_right h]; exact hSσ
    · rw [max_eq_left h, div_self hσ.ne']; exact h1S
  have hq0 : 0 ≤ max σ 1 / σ := by positivity
  have e1 : ∀ X : ℝ, X * max σ 1 / σ = X * (max σ 1 / σ) := fun X => mul_div_assoc _ _ _
  unfold cubeChainBound cubeChainBoundOne cubeChainBoundTwo cubeChainBoundBar
  rw [e1, e1]
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hR1 : 0 ≤ (6 * (d : ℝ) * 3 ^ 7) ^ (1 - 2 / t) := by positivity
  have hR2 : 0 ≤ ((d : ℝ) ^ (t / 2 - 1) * (1 + 3 ^ (t - 1) * (1 + 2 ^ t + (d : ℝ) ^ t)) * At) ^
      (2 / t) := by positivity
  have hR3 : 0 ≤ (20 * (d : ℝ) * 3 ^ 7) ^ (1 - 2 / t) := by positivity
  have hR4 : 0 ≤ ((d : ℝ) ^ (t / 2 - 1) * At) ^ (2 / t) := by positivity
  have hR6 : 0 ≤ (10 * (3 : ℝ) ^ 7) ^ γ := by positivity
  generalize (6 * (d : ℝ) * 3 ^ 7) ^ (1 - 2 / t) = R1 at hR1 ⊢
  generalize ((d : ℝ) ^ (t / 2 - 1) * (1 + 3 ^ (t - 1) * (1 + 2 ^ t + (d : ℝ) ^ t)) * At) ^
    (2 / t) = R2 at hR2 ⊢
  generalize (20 * (d : ℝ) * 3 ^ 7) ^ (1 - 2 / t) = R3 at hR3 ⊢
  generalize ((d : ℝ) ^ (t / 2 - 1) * At) ^ (2 / t) = R4 at hR4 ⊢
  generalize ((2 * (d : ℝ)) ^ (t / (t - 2)) / (1 - γ * (t / (t - 2)))) ^ (1 - 2 / t) = R5 at hW ⊢
  generalize (10 * (3 : ℝ) ^ 7) ^ γ = R6 at hR6 ⊢
  have hσ0 := hσ.le
  have hS0 : 0 ≤ S := by linarith
  have hmx0 : 0 ≤ max σ 1 := by linarith
  have hex : 0 ≤ Real.exp (γ + 4 * γ ^ 2) := (Real.exp_pos _).le
  gcongr

/-! ### The hypothesis forms -/

/-- **Mesoscopic convergence of `μ` and `ν` for the law of the environment**, with constants
chosen before the law (Armstrong and Dario, Definition 5.12, Proposition 5.13 and (6.4)–(6.5), on
the triadic cubes of scale `⌈m/8⌉` contained in `□_m`): for `ā = σ I` with `c ≤ σ ≤ c⁻¹` there is
a random scale `𝒩 ≤ O_s(C)` such that for `3^m ≥ 𝒩`, every such cube `T` and all `q, ξ`,
`|μ(T, q) + (1/2) q · ā⁻¹ q| ≤ C |q|² 3^{-mα}` and
`|ν(T, ξ) − (1/2) ξ · ā ξ| ≤ C |ξ|² 3^{-mα}`. -/
def EnvMesoscopicConvergence (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1) (prob : unitInterval)
    (c : ℝ) : Prop :=
  ∃ s α C : ℝ, 0 < s ∧ 0 < α ∧ 0 < C ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∀ σ : ℝ, c ≤ σ → σ ≤ c⁻¹ → envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) →
    ∃ N : Environment d lam → ℝ, Measurable N ∧ (∀ a, 0 ≤ N a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) N s C ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ m : ℕ, N a ≤ 3 ^ m →
        ∀ T : TriadicCube d, T.scale = (m + 7) / 8 →
          T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → ∀ q ξ : Fin d → ℝ,
            |envCubeMu a T q + 1 / 2 * ∑ i, q i * ((envAhom h)⁻¹ *ᵥ q) i| ≤
                C * (∑ i, q i ^ 2) * (3 : ℝ) ^ (-(α * m)) ∧
              |envCubeNu a T ξ - 1 / 2 * ∑ i, ξ i * (envAhom h *ᵥ ξ) i| ≤
                C * (∑ i, ξ i ^ 2) * (3 : ℝ) ^ (-(α * m))

/-- **Minimal scales of the partition into good cubes for the laws of the environment with a
given occupation probability**, with constants chosen before the law: for every `t ≥ 1` a random
scale `𝓜_t ≤ O_s(C)` such that `3^m ≥ 𝓜_t` implies
`|□_m|⁻¹ Σ_{x ∈ □_m} size(□_𝒫(x))^t ≤ C` and `size(□_𝒫(x)) ≤ 3^{dm/(d+t)}` for `x ∈ □_m`. -/
def EnvMinimalScalesUnif (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1) (prob : unitInterval) :
    Prop :=
  ∀ t : ℝ, 1 ≤ t → ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∃ M : Environment d lam → ℝ, Measurable M ∧ (∀ a, 0 ≤ M a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) M s C ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ m : ℕ, M a ≤ 3 ^ m →
        (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) x).scale) ^ t) / ((3 : ℝ) ^ m) ^ d ≤ C ∧
          ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            (3 : ℝ) ^ (partitionCube (openEdges a) x).scale ≤ (3 : ℝ) ^ ((d : ℝ) * m / (d + t))

/-- The minimal scales of the partition for the laws of the environment, from the unit statement
at the occupation probability. -/
theorem envMinimalScalesUnif_holds [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) : EnvMinimalScalesUnif d lam prob := by
  intro t ht
  obtain ⟨s, C, hs, hC, hms⟩ := cubeMinimalScales_holds hd hpc t ht
  obtain ⟨M, hMm, hM0, hMos, hM⟩ := hms
  refine ⟨s, C, hs, hC, fun P₀ h hprob => ?_⟩
  subst hprob
  exact ⟨fun a => M (openEdges a), hMm.comp measurable_openEdges, fun a => hM0 _,
    IsOsBond.comp_openEdges h.carried hMm hMos, ae_openEdges h.carried hM⟩

end Rigidity.Conductance
