import PercolationClusterHomogenization.Proofs.Regularity.BallExcess

/-!
# A single approximant down to the original minimal scale

A degree-dependent multiple of a minimal scale can be absorbed into the approximation constant
while retaining a single approximant for all smaller balls.
-/

namespace Rigidity.Proofs.Regularity

variable {F : Type*} [AddCommGroup F]

/-- Extend a single-approximant estimate from the scale `c * X` down to `X`. -/
theorem exists_mem_forall_le_of_enlarged_scale (N : ℝ → AddGroupSeminorm F)
    (P : AddSubgroup F) {X R c K CV γ ν : ℝ} (hX : 0 < X) (hXR : 2 * X ≤ R) (hc : 1 ≤ c)
    (hCV : 0 ≤ CV) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hmono : RadiusMonotone N X R CV γ) (u : F)
    (hLarge : 2 * (c * X) ≤ R → ∃ w ∈ P, ∀ r, c * X ≤ r → r ≤ R / 2 →
      N r (u - w) ≤ K * (r / R) ^ ν * N R u) :
    ∃ w ∈ P, ∀ r, X ≤ r → r ≤ R / 2 →
      N r (u - w) ≤ CV * max K 1 * (2 * c) ^ (γ + ν) * (r / R) ^ ν * N R u := by
  have hR : 0 < R := by linarith
  have hcX : X ≤ c * X := le_mul_of_one_le_left hX.le hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hCN : 0 ≤ max K 1 := zero_le_one.trans (le_max_right _ _)
  have hU : 0 ≤ N R u := apply_nonneg _ _
  suffices ∃ w ∈ P, ∀ r, X ≤ r → r ≤ R / 2 → ∃ t : ℝ, r ≤ t ∧ t ≤ R ∧ t ≤ 2 * c * r ∧
      N t (u - w) ≤ max K 1 * (t / R) ^ ν * N R u by
    obtain ⟨w, hw, ha⟩ := this
    refine ⟨w, hw, fun r hr hrr => ?_⟩
    obtain ⟨t, hrt, htr, ht, hE⟩ := ha r hr hrr
    have hr₀ := hX.trans_le hr
    have ht₀ := hr₀.trans_le hrt
    have hratio : t / r ≤ 2 * c := (div_le_iff₀ hr₀).2 ht
    have hnorm := hmono (u - w) r t hr hrt htr
    have hpow := Real.rpow_le_rpow (div_nonneg ht₀.le hr₀.le) hratio hγ
    have hrate : (t / R) ^ ν ≤ (2 * c) ^ ν * (r / R) ^ ν := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      apply Real.rpow_le_rpow (div_nonneg ht₀.le hR.le) _ hν
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ht hR.le
    calc N r (u - w) ≤ CV * (t / r) ^ γ * N t (u - w) := hnorm
      _ ≤ CV * (2 * c) ^ γ * (max K 1 * ((2 * c) ^ ν * (r / R) ^ ν) * N R u) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hCV) _ (apply_nonneg _ _) (by positivity)
        exact hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hCN) hU)
      _ = _ := by rw [Real.rpow_add (by positivity)]; ring
  by_cases hR' : 2 * (c * X) ≤ R
  · obtain ⟨w, hw, h⟩ := hLarge hR'
    refine ⟨w, hw, fun r hr hrr => ?_⟩
    let t := max r (c * X)
    have hrt : r ≤ t := le_max_left _ _
    have ht : t ≤ R / 2 := max_le hrr (by linarith)
    refine ⟨t, hrt, ht.trans (by linarith), ?_, ?_⟩
    · apply max_le
      · exact le_mul_of_one_le_left (hX.le.trans hr) (by linarith)
      · have h₁ := mul_le_mul_of_nonneg_left hr hc₀
        linarith [mul_nonneg hc₀ (hX.le.trans hr)]
    · exact (h t (le_max_right _ _) ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hU)
  · refine ⟨0, P.zero_mem, fun r hr hrr => ⟨R, by linarith, le_rfl, ?_, ?_⟩⟩
    · have h := mul_le_mul_of_nonneg_left hr hc₀
      linarith
    · rw [sub_zero, div_self hR.ne', Real.one_rpow, mul_one]
      exact le_mul_of_one_le_left hU (le_max_right _ _)


/-- A power bound above a fixed multiple of a minimal scale extends down to that scale. -/
theorem seminorm_le_pow_of_enlarged_scale (N : ℝ → AddGroupSeminorm F)
    (u : F) {X B CV γ K η : ℝ} (hX : 0 < X) (hB : 1 ≤ B)
    (hCV : 0 ≤ CV) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hMono : ∀ r s, X ≤ r → r ≤ s → N r u ≤ CV * (s / r) ^ γ * N s u)
    (hBound : ∀ r, B * X ≤ r → N r u ≤ K * r ^ η) :
    ∀ r, X ≤ r → N r u ≤ max 1 (CV * B ^ (γ + η)) * K * r ^ η := by
  intro r hr
  have hr₀ := hX.trans_le hr
  let s := B * X
  have hB₀ := one_pos.trans_le hB
  by_cases hLarge : s ≤ r
  · refine (hBound r hLarge).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left 1 (CV * B ^ (γ + η))) hK)
      (Real.rpow_nonneg hr₀.le η)
  · have hrs : r ≤ s := le_of_not_ge hLarge
    have hs₀ := hr₀.trans_le hrs
    have hsr : s ≤ B * r := mul_le_mul_of_nonneg_left hr hB₀.le
    have hRatio : s / r ≤ B := (div_le_iff₀ hr₀).2 hsr
    have hPow : s ^ η ≤ B ^ η * r ^ η := by
      rw [← Real.mul_rpow hB₀.le hr₀.le]
      exact Real.rpow_le_rpow hs₀.le hsr hη
    calc
      _ ≤ CV * (s / r) ^ γ * N s u := hMono r s hr hrs
      _ ≤ CV * B ^ γ * (K * (B ^ η * r ^ η)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hRatio hγ) hCV)
          ((hBound s le_rfl).trans (mul_le_mul_of_nonneg_left hPow hK))
          (apply_nonneg _ _) (by positivity)
      _ = (CV * B ^ (γ + η)) * K * r ^ η := by rw [Real.rpow_add hB₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hK) (Real.rpow_nonneg hr₀.le _)

end Rigidity.Proofs.Regularity
