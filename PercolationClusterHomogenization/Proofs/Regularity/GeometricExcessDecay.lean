import PercolationClusterHomogenization.Proofs.Regularity.SinglePolynomial

/-!
# Geometric decay from one-sided harmonic approximation
-/

namespace Rigidity.Proofs.Regularity

variable {F : Type*} [AddCommGroup F]

/-- An approximation at one fixed ratio yields excess decay at all scales. The ambient
harmonic class needs to be stable under subtraction of members of the approximation subgroup. -/
theorem ballExcess_le_of_one_step (N : ℝ → AddGroupSeminorm F) (P : AddSubgroup F)
    (A : ℝ → Set F) {X R θ ν CV γ : ℝ} (hX : 0 < X) (hXR : X ≤ R)
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hν : 0 ≤ ν) (hCV : 0 ≤ CV) (hγ : 0 ≤ γ)
    (hmono : RadiusMonotone N X R CV γ)
    (hsub : ∀ t, ∀ u ∈ A t, ∀ w ∈ P, u - w ∈ A t)
    (hstep : ∀ t, X ≤ θ * t → t ≤ R → ∀ v ∈ A t,
      ballExcess N P (θ * t) v ≤ θ ^ ν * N t v)
    (u : F) (hu : ∀ t, t ≤ R → u ∈ A t) {r : ℝ} (hr : X ≤ r) (hrR : r ≤ R) :
    ballExcess N P r u ≤ (CV * (1 / θ) ^ (γ + ν)) * (r / R) ^ ν * N R u := by
  let D (t : ℝ) := ballExcess N P t u
  have hR := hX.trans_le hXR
  have hr₀ := hX.trans_le hr
  have hθ₀ : 0 ≤ θ ^ ν := by positivity
  have hDstep (t : ℝ) (ht : X ≤ θ * t) (htR : t ≤ R) : D (θ * t) ≤ θ ^ ν * D t := by
    change D (θ * t) ≤ θ ^ ν * ballExcess N P t u
    rw [ballExcess, Real.mul_iInf_of_nonneg hθ₀]
    apply le_ciInf
    intro w
    calc
      D (θ * t) = ballExcess N P (θ * t) (u - w) :=
        (ballExcess_sub_mem N P (θ * t) u w.property).symm
      _ ≤ _ := hstep t ht htR _ (hsub t u (hu t htR) _ w.property)
  have hTop : D R ≤ N R u := by
    simpa only [sub_zero] using ballExcess_le N P (s := R) (u := u) P.zero_mem
  let ρ (m : ℕ) := θ ^ m * R
  have hρ₀ (m : ℕ) : 0 < ρ m := by dsimp [ρ]; positivity
  have hρR (m : ℕ) : ρ m ≤ R :=
    mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ₁.le)
  have hρ_succ (m : ℕ) : ρ (m + 1) = θ * ρ m := by dsimp [ρ]; rw [pow_succ]; ring
  have hρX : ∀ m : ℕ, X ≤ ρ m → D (ρ m) ≤ (θ ^ m) ^ ν * N R u := by
    intro m
    induction m with
    | zero => intro _; simpa [ρ] using hTop
    | succ m ih =>
      intro hm
      rw [hρ_succ] at hm
      have ht : X ≤ ρ m := hm.trans (mul_le_of_le_one_left (hρ₀ m).le hθ₁.le)
      have hh := hDstep (ρ m) hm (hρR m)
      rw [hρ_succ]
      refine hh.trans ((mul_le_mul_of_nonneg_left (ih ht) hθ₀).trans_eq ?_)
      rw [pow_succ, Real.mul_rpow (by positivity) hθ.le]
      ring
  obtain ⟨m, hm₁, hm₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hr₀ hR)
    ((div_le_one hR).mpr hrR) hθ hθ₁
  have hm₁' : ρ (m + 1) < r := (lt_div_iff₀ hR).1 hm₁
  have hm₂' : r ≤ ρ m := (div_le_iff₀ hR).1 hm₂
  have hratio : ρ m / r ≤ 1 / θ := by
    rw [div_le_div_iff₀ hr₀ hθ, one_mul]
    rw [hρ_succ] at hm₁'
    linarith only [hm₁']
  have hcoef := Real.rpow_le_rpow (by positivity : 0 ≤ ρ m / r) hratio hγ
  have harg : θ ^ m ≤ (1 / θ) * (r / R) := by
    have he : θ ^ m = (ρ m / r) * (r / R) := by dsimp [ρ]; field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  have hrate := Real.rpow_le_rpow (pow_nonneg hθ.le m) harg hν
  rw [Real.mul_rpow (by positivity) (by positivity)] at hrate
  have hN : 0 ≤ N R u := apply_nonneg _ _
  calc
    D r ≤ CV * (ρ m / r) ^ γ * D (ρ m) :=
      ballExcess_le_of_radiusMonotone N P hCV hmono hr hm₂' (hρR m) hr₀ u
    _ ≤ CV * (1 / θ) ^ γ * ((θ ^ m) ^ ν * N R u) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hcoef hCV) _ (ballExcess_nonneg N P _ _) (by positivity)
      exact hρX m (hr.trans hm₂')
    _ ≤ CV * (1 / θ) ^ γ * (((1 / θ) ^ ν * (r / R) ^ ν) * N R u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrate hN) (by positivity)
    _ = _ := by rw [Real.rpow_add (one_div_pos.mpr hθ)]; ring

end Rigidity.Proofs.Regularity
