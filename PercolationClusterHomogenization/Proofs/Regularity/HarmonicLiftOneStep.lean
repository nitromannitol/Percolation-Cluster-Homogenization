import PercolationClusterHomogenization.Proofs.Regularity.BallExcess

/-!
# One-step decay after lifting polynomial approximants

An approximation by global harmonic functions on one smaller ball follows from mesoscopic excess
decay and quantitative lifts of the polynomials. The radius can be required to exceed a
deterministic multiple of the original minimal scale.
-/

namespace Rigidity.Proofs.Regularity

universe u

variable {F : Type*} [AddCommGroup F]

/-- If every member of `P` has a relative approximation in `Q`, the excess over `Q` is
controlled by the excess over `P` and the norm of the function. -/
theorem ballExcess_le_of_relative_approximation (N : ℝ → AddGroupSeminorm F)
    (P Q : AddSubgroup F) (r : ℝ) {e : ℝ} (he : 0 ≤ e)
    (hlift : ∀ p ∈ P, ∃ w ∈ Q, N r (p - w) ≤ e * N r p) (u : F) :
    ballExcess N Q r u ≤ (1 + e) * ballExcess N P r u + e * N r u := by
  have h : ∀ p ∈ P, ballExcess N Q r u - e * N r u ≤ (1 + e) * N r (u - p) := by
    intro p hp
    obtain ⟨w, hw, hwp⟩ := hlift p hp
    have h₁ := ballExcess_le N Q (s := r) (u := u) hw
    have h₂ := map_add_le_add (N r) (u - p) (p - w)
    rw [sub_add_sub_cancel] at h₂
    have h₃ := map_add_le_add (N r) (p - u) u
    rw [sub_add_cancel, ← neg_sub u p, map_neg_eq_map] at h₃
    linarith only [h₁, h₂, hwp, mul_le_mul_of_nonneg_left h₃ he]
  have hi : ballExcess N Q r u - e * N r u ≤ (1 + e) * ballExcess N P r u := by
    rw [show (1 + e) * ballExcess N P r u = ⨅ p : P, (1 + e) * N r (u - p) from
      Real.mul_iInf_of_nonneg (show 0 ≤ 1 + e by positivity) _]
    exact le_ciInf fun p => h p p.property
  linarith only [hi]

/-- Mesoscopic polynomial decay and relative lifting imply one-step decay with exponent
`k + β`, for every `0 < β < 1`. The smaller ball need only exceed a fixed multiple of
the scale on which the two hypotheses hold. -/
theorem exists_ballExcess_one_step_of_lifts (k : ℕ) {CV γ K L α δ β : ℝ}
    (hCV : 0 ≤ CV) (hK : 0 < K) (hL : 0 ≤ L)
    (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∃ B : ℝ, 1 ≤ B ∧
      ∀ {F : Type u} [AddCommGroup F] (N : ℝ → AddGroupSeminorm F)
        (P Q : AddSubgroup F) (A : ℝ → Set F) (X R : ℝ), 1 ≤ X →
        RadiusMonotone N X R CV γ →
        (∀ t, t ≤ R → ∀ u ∈ A t, ∀ r, X ≤ r → r ≤ t / 2 →
          ballExcess N P r u ≤ K * (r / t) ^ (k + 1) * ballExcess N P t u +
            K * r ^ (-α) * (r / t) * N t u) →
        (∀ r, X ≤ r → ∀ p ∈ P, ∃ w ∈ Q, N r (p - w) ≤ L * r ^ (-δ) * N r p) →
        ∀ t, B * X ≤ θ * t → t ≤ R → ∀ u ∈ A t,
          ballExcess N Q (θ * t) u ≤ θ ^ ((k : ℝ) + β) * N t u := by
  let ν := (k : ℝ) + β
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  let a := 1 / (8 * K)
  have ha : 0 < a := by dsimp [a]; positivity
  let θ := min (1 / 2) (a ^ (1 / (1 - β)))
  have hθ₀ : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos ha _)
  have hθ₂ : θ ≤ 1 / 2 := min_le_left _ _
  have hθ₁ : θ ≤ 1 := hθ₂.trans (by norm_num)
  have hθa : θ ^ (1 - β) ≤ a := by
    calc θ ^ (1 - β) ≤ (a ^ (1 / (1 - β))) ^ (1 - β) :=
          Real.rpow_le_rpow hθ₀.le (min_le_right _ _) (by linarith)
      _ = a := by
        rw [← Real.rpow_mul ha.le, one_div_mul_cancel (by linarith : 1 - β ≠ 0), Real.rpow_one]
  have hθrate : K * θ ^ (k + 1) ≤ θ ^ ν / 8 := by
    rw [← Real.rpow_natCast, show ((k + 1 : ℕ) : ℝ) = ν + (1 - β) by
      dsimp [ν]; push_cast; ring, Real.rpow_add hθ₀]
    calc _ ≤ K * (θ ^ ν * a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθa (by positivity)) hK.le
      _ = _ := by dsimp [a]; field_simp
  let C := CV * (1 / θ) ^ γ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let e := θ ^ ν / (4 * (1 + C))
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (1 + C))).2
    have hθν := Real.rpow_le_one hθ₀.le hθ₁ hν
    linarith only [hθν, hC]
  have heC : e * C ≤ θ ^ ν / 4 := by
    calc e * C ≤ e * (1 + C) := mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = _ := by dsimp [e]; field_simp
  let B := max 1 (max ((4 * K / θ ^ ν) ^ (1 / α)) ((L / e) ^ (1 / δ)))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨θ, hθ₀, hθ₂, B, hB, ?_⟩
  intro F _ N P Q A X R hX hmono hdecay hlift t ht htR u hu
  let r := θ * t
  have hBr : B ≤ r := (le_mul_of_one_le_right (zero_le_one.trans hB) hX).trans ht
  have hXr : X ≤ r := (le_mul_of_one_le_left (zero_le_one.trans hX) hB).trans ht
  have hr₀ : 0 < r := zero_lt_one.trans_le (hX.trans hXr)
  have ht₀ : 0 < t := (mul_pos_iff_of_pos_left hθ₀).mp hr₀
  have hrt : r ≤ t / 2 := by
    rw [show t / 2 = (1 / 2) * t by ring]
    exact mul_le_mul_of_nonneg_right hθ₂ ht₀.le
  have hratio : r / t = θ := mul_div_cancel_right₀ _ ht₀.ne'
  have hratio' : t / r = 1 / θ := by dsimp [r]; field_simp
  have hdec : K * r ^ (-α) ≤ θ ^ ν / 4 := by
    have hbase : (4 * K / θ ^ ν) ^ (1 / α) ≤ r :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hBr
    have hs := Real.rpow_le_rpow (by positivity) hbase hα.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hs
    rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr₀ _)]
    calc K = (θ ^ ν / 4) * (4 * K / θ ^ ν) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hrel : L * r ^ (-δ) ≤ e := by
    have hbase : (L / e) ^ (1 / δ) ≤ r :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hBr
    have hs := Real.rpow_le_rpow (by positivity) hbase hδ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at hs
    rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr₀ _)]
    exact (div_le_iff₀ he).1 hs |>.trans_eq (mul_comm _ _)
  have hnorm : N r u ≤ C * N t u := by
    have h := hmono u r t hXr (hrt.trans (by linarith)) htR
    rwa [hratio'] at h
  have hP : ballExcess N P r u ≤ (θ ^ ν / 8 + θ ^ ν / 4) * N t u := by
    have h := hdecay t htR u hu r hXr hrt
    rw [hratio] at h
    have h₁ := mul_le_mul hθrate (ballExcess_le_self N P t u)
      (ballExcess_nonneg N P t u) (by positivity)
    have h₂ := mul_le_mul hdec hθ₁ hθ₀.le (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (apply_nonneg (N t) u)
    rw [add_mul]
    linarith only [h, h₁, h₃]
  have hQ := ballExcess_le_of_relative_approximation N P Q r he.le (fun p hp => by
    obtain ⟨w, hw, hwp⟩ := hlift r hXr p hp
    exact ⟨w, hw, hwp.trans (mul_le_mul_of_nonneg_right hrel (apply_nonneg (N r) p))⟩) u
  calc ballExcess N Q r u ≤ (1 + e) * ballExcess N P r u + e * N r u := hQ
    _ ≤ 2 * ((θ ^ ν / 8 + θ ^ ν / 4) * N t u) + θ ^ ν / 4 * N t u := by
      apply add_le_add
      · exact mul_le_mul (by linarith only [he₁]) hP (ballExcess_nonneg N P r u) (by norm_num)
      · exact (mul_le_mul_of_nonneg_left hnorm he.le).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right heC (apply_nonneg (N t) u))
    _ = θ ^ ν * N t u := by ring


end Rigidity.Proofs.Regularity
