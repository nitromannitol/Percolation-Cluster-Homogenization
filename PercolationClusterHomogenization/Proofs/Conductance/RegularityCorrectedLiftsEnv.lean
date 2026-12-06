import PercolationClusterHomogenization.Proofs.Conductance.RegularityGlobalLimitEnv

/-!
# Corrected lifts at all radii with conductances

The weighted versions of `exists_correctedPolynomialLift` and
`exists_correctedPolynomialLift_all_radii`: local approximations with the sharp decay, a
polynomial growth and a volume comparison give a globally harmonic function close to a given
function at every scale. The estimates on the norms are those of the unit statements.
-/

namespace Rigidity.Conductance

open Finset Filter LatticeProb LatticeProb.Percolation Rigidity.Proofs.Regularity
open scoped Topology

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Local approximations to a target with subleading growth admit a global harmonic lift. -/
theorem exists_envCorrectedPolynomialLift
    (k : ℕ) {δ β V γ H G : ℝ}
    (_hδ : 0 < δ) (hδ₁ : δ < 1) (hβ : 1 - δ < β) (hβ₁ : β < 1)
    (hV : 0 ≤ V) (_hγ : 0 ≤ γ) (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
      (P : AddSubgroup (C → ℝ)) (X : ℝ), 1 ≤ X →
      (∀ g ∈ P, ∀ x, envComponentLaplacian a C g x = 0) →
      (∀ (s R : ℝ), X ≤ s → s ≤ R → ∀ g : C → ℝ,
        componentBallL2 C 0 s g ≤ V * (R / s) ^ γ * componentBallL2 C 0 R g) →
      (∀ (R : ℝ), 2 * X ≤ R → ∀ g : C → ℝ, EnvHarmonicOnBall a C g R →
        ∃ w ∈ P, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (g - w) ≤
            H * (r / R) ^ ((k : ℝ) + β) * componentBallL2 C 0 R g) →
      (∀ w ∈ P, ∀ (r R : ℝ), X ≤ r → r ≤ R →
        componentBallL2 C 0 R w ≤ G * (R / r) ^ k * componentBallL2 C 0 r w) →
      ∀ (A : ℝ), 0 ≤ A → ∀ (f : C → ℝ) (v : ℕ → C → ℝ),
      (∀ j, EnvHarmonicOnBall a C (v j) (correctedLiftRadius X j)) →
      (∀ j, componentBallL2 C 0 (correctedLiftRadius X j) (v j - f) ≤
        A * ((3 : ℝ) ^ ((k : ℝ) + 1 - δ)) ^ j) →
      ∃ u : C → ℝ, (∀ x, envComponentLaplacian a C u x = 0) ∧
        ∀ j, componentBallL2 C 0 (correctedLiftRadius X j) (u - f) ≤
          Q * A * ((3 : ℝ) ^ ((k : ℝ) + 1 - δ)) ^ j := by
  classical
  let rb : ℝ := (3 : ℝ) ^ ((k : ℝ) + 1 - δ)
  let t : ℝ := (3 : ℝ) ^ ((k : ℝ) + β)
  let ra : ℝ := (3 : ℝ) ^ k / rb
  let z : ℝ := rb / t
  let E : ℝ := V * (3 : ℝ) ^ γ * rb + 1
  let F : ℝ := V * (3 : ℝ) ^ γ + H
  let P₀ : ℝ := G * (9 : ℝ) ^ k * F * E / rb
  let T₀ : ℝ := E * (H + 1 + G * (3 : ℝ) ^ k * F)
  have hb₀ : 0 < rb := by dsimp [rb]; positivity
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have hq : (3 : ℝ) ^ k < rb := by
    dsimp only [rb]
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hbt : rb < t := by
    dsimp only [rb, t]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have ha₀ : 0 ≤ ra := by dsimp [ra]; positivity
  have ha : ra < 1 := (div_lt_one hb₀).2 hq
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hz : z < 1 := (div_lt_one ht₀).2 hbt
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  let Q := 1 + P₀ / (1 - ra) + T₀ / (1 - z)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q, hQ, ?_⟩
  intro a C P X hX hglobal hvolume happrox hgrowth A hA f v hv hV
  let N : ℝ → AddGroupSeminorm (C → ℝ) := componentBallSeminorm C 0
  let R : ℕ → ℝ := correctedLiftRadius X
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hR₀ (j : ℕ) : 0 < R j := correctedLiftRadius_pos hX₀ j
  have hRthird (j : ℕ) : X ≤ R j / 3 := by
    have hp : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
    dsimp [R, correctedLiftRadius]
    nlinarith [mul_nonneg (zero_le_one.trans hX) (sub_nonneg.mpr hp)]
  have hRtwo (j : ℕ) : 2 * X ≤ R j := by
    have h := hRthird j
    linarith
  have hRmono {i j : ℕ} (hij : i ≤ j) : R i ≤ R j :=
    correctedLiftRadius_le (zero_le_one.trans hX) hij
  have hRsucc (j : ℕ) : R (j + 1) = 3 * R j := correctedLiftRadius_succ X j
  have hRg (j : ℕ) : EnvHarmonicOnBall a C (v (j + 1) - v j) (R j) :=
    ((hv (j + 1)).mono (hRmono (Nat.le_succ j))).sub (hv j)
  have hNsub (s : ℝ) (u v : C → ℝ) : N s (u - v) ≤ N s u + N s v := by
    rw [sub_eq_add_neg]
    exact (map_add_le_add (N s) _ _).trans (by rw [map_neg_eq_map])
  have hinc (j : ℕ) : N (R j) (v (j + 1) - v j) ≤ E * A * rb ^ j := by
    have hstep := hvolume (R j) (R (j + 1)) (by have := hRthird j; linarith)
      (hRmono (Nat.le_succ j)) (v (j + 1) - f)
    have hratio : R (j + 1) / R j = 3 := by rw [hRsucc]; field_simp [ne_of_gt (hR₀ j)]
    rw [hratio] at hstep
    have h₁ := hstep.trans (mul_le_mul_of_nonneg_left (hV (j + 1)) (by positivity))
    have h₂ := hV j
    have he : v (j + 1) - v j = (v (j + 1) - f) - (v j - f) := by abel
    rw [he]
    have ht := hNsub (R j) (v (j + 1) - f) (v j - f)
    change N (R j) (v (j + 1) - f) ≤ V * (3 : ℝ) ^ γ * (A * rb ^ (j + 1)) at h₁
    change N (R j) (v j - f) ≤ A * rb ^ j at h₂
    rw [pow_succ] at h₁
    dsimp only [E]
    nlinarith only [ht, h₁, h₂]
  have hwexists (j : ℕ) : ∃ w ∈ P, ∀ r : ℝ, X ≤ r → r ≤ R j / 2 →
      N r ((v (j + 1) - v j) - w) ≤ H * (r / R j) ^ ((k : ℝ) + β) *
        N (R j) (v (j + 1) - v j) :=
    happrox (R j) (hRtwo j) (v (j + 1) - v j) (hRg j)
  choose w hwP hw using hwexists
  have hexp : 0 ≤ (k : ℝ) + β := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hwthird (j : ℕ) : N (R j / 3) (w j) ≤ F * E * A * rb ^ j := by
    have hs : R j / 3 ≤ R j / 2 := by have := hR₀ j; linarith
    have hvol := hvolume (R j / 3) (R j) (hRthird j) (by linarith [hR₀ j])
      (v (j + 1) - v j)
    have hrat : R j / (R j / 3) = 3 := by field_simp [ne_of_gt (hR₀ j)]
    rw [hrat] at hvol
    have hlocal := hw j (R j / 3) (hRthird j) hs
    have hrat' : (R j / 3) / R j = (1 : ℝ) / 3 := by field_simp [ne_of_gt (hR₀ j)]
    rw [hrat'] at hlocal
    have hp : ((1 : ℝ) / 3) ^ ((k : ℝ) + β) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hexp
    have hi : 0 ≤ N (R j) (v (j + 1) - v j) := apply_nonneg _ _
    have hloc' : N (R j / 3) ((v (j + 1) - v j) - w j) ≤
        H * N (R j) (v (j + 1) - v j) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hH) hi
      nlinarith only [hlocal, this]
    have he : w j = (v (j + 1) - v j) - ((v (j + 1) - v j) - w j) := by abel
    have ht := hNsub (R j / 3) (v (j + 1) - v j) ((v (j + 1) - v j) - w j)
    have hNle : N (R j / 3) (w j) ≤ F * N (R j) (v (j + 1) - v j) := by
      rw [he] at ⊢
      change N (R j / 3) (v (j + 1) - v j) ≤
        V * (3 : ℝ) ^ γ * N (R j) (v (j + 1) - v j) at hvol
      dsimp [F]
      linarith only [ht, hvol, hloc']
    exact hNle.trans (by
      have h := mul_le_mul_of_nonneg_left (hinc j) hF
      nlinarith only [h])
  have hwdiag (j : ℕ) : N (R j) (w j) ≤ G * (3 : ℝ) ^ k * (F * E * A * rb ^ j) := by
    have h := hgrowth (w j) (hwP j) (R j / 3) (R j) (hRthird j) (by linarith [hR₀ j])
    have he : R j / (R j / 3) = 3 := by field_simp [ne_of_gt (hR₀ j)]
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hwthird j) (by positivity))
  have hPast : ∀ j i : ℕ, i < j → N (R j) (w i) ≤
      (P₀ * A * rb ^ j) * ra ^ (j - 1 - i) := by
    intro j i hij
    have hthird : R i / 3 ≤ R j := (by linarith [hR₀ i] : R i / 3 ≤ R i).trans
      (hRmono (Nat.le_of_lt hij))
    have hg := hgrowth (w i) (hwP i) (R i / 3) (R j) (hRthird i) hthird
    rw [show R j / (R i / 3) = 9 * (3 : ℝ) ^ (j - 1 - i) from
      correctedLiftRadius_div_third hX₀ hij] at hg
    have h₁ := mul_le_mul_of_nonneg_left (hwthird i)
      (show 0 ≤ G * (9 * (3 : ℝ) ^ (j - 1 - i)) ^ k by positivity)
    have he : G * (9 * (3 : ℝ) ^ (j - 1 - i)) ^ k * (F * E * A * rb ^ i) =
        (P₀ * A * rb ^ j) * ra ^ (j - 1 - i) := by
      have hj : j = i + (j - 1 - i) + 1 := by omega
      have hp : ((3 : ℝ) ^ (j - 1 - i)) ^ k = ((3 : ℝ) ^ k) ^ (j - 1 - i) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hbpow : rb ^ j = rb ^ i * rb ^ (j - 1 - i) * rb := by
        calc
          rb ^ j = rb ^ (i + (j - 1 - i) + 1) := congrArg (fun n : ℕ => rb ^ n) hj
          _ = _ := by rw [pow_succ, pow_add]
      dsimp only [P₀, ra]
      rw [mul_pow, hp, hbpow, div_pow]
      field_simp
    exact hg.trans (h₁.trans_eq he)
  have hLater : ∀ j i : ℕ, j ≤ i → N (R j) (v (i + 1) - v i - w i) ≤
      (T₀ * A * rb ^ j) * z ^ (i - j) := by
    intro j i hji
    by_cases hji' : j = i
    · subst j
      simp only [Nat.sub_self, pow_zero, mul_one]
      have he : v (i + 1) - v i - w i = (v (i + 1) - v i) - w i := rfl
      rw [he]
      have h := hNsub (R i) (v (i + 1) - v i) (w i)
      have hD := hwdiag i
      dsimp only [T₀]
      have hp : 0 ≤ E * H * A * rb ^ i := by positivity
      nlinarith only [h, hinc i, hD, hp]
    · have hlt : j < i := lt_of_le_of_ne hji hji'
      have hsmall : R j ≤ R i / 2 := by
        have h := hRmono (show j + 1 ≤ i by omega)
        rw [hRsucc] at h
        have := hR₀ j
        linarith
      have hl := hw i (R j) (by have := hRthird j; linarith) hsmall
      have hr : (R j / R i) ^ ((k : ℝ) + β) = (t⁻¹) ^ (i - j) :=
        correctedLiftRadius_div_rpow hX₀ hji _
      rw [hr] at hl
      have h₁ := mul_le_mul_of_nonneg_left (hinc i)
        (show 0 ≤ H * (t⁻¹) ^ (i - j) by positivity)
      have hC : H * E ≤ T₀ := by
        dsimp [T₀]
        nlinarith [mul_nonneg hG (mul_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ k) hF)]
      have he : H * (t⁻¹) ^ (i - j) * (E * A * rb ^ i) =
          (H * E * A * rb ^ j) * z ^ (i - j) := by
        have hi : i = j + (i - j) := by omega
        have hbpow : rb ^ i = rb ^ j * rb ^ (i - j) := by
          rw [← pow_add, ← hi]
        dsimp only [z]
        rw [hbpow, div_pow, inv_pow]
        ring
      have h₂ : (H * E * A * rb ^ j) * z ^ (i - j) ≤
          (T₀ * A * rb ^ j) * z ^ (i - j) := by
        gcongr
      exact hl.trans (h₁.trans_eq he |>.trans h₂)
  obtain ⟨u, hu, hbound⟩ := exists_envGlobalHarmonic_of_corrected_approximations a C P X hX₀ v w f
    (fun j => A * rb ^ j) (fun j => P₀ * A * rb ^ j) (fun j => T₀ * A * rb ^ j)
    ha₀ ha hz₀ hz (fun _ => by positivity) (fun _ => by positivity)
    hglobal hv hwP hV hPast hLater
  refine ⟨u, hu, fun j => ?_⟩
  have he : A * rb ^ j + (P₀ * A * rb ^ j) / (1 - ra) +
      (T₀ * A * rb ^ j) / (1 - z) = Q * A * rb ^ j := by
    dsimp [Q]
    ring
  exact (hbound j).trans_eq he

/-- Uniform local approximations at every radius have a globally harmonic lift with the
same power-law growth. -/
theorem exists_envCorrectedPolynomialLift_all_radii
    (k : ℕ) {δ β V γ H G : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hβ : 1 - δ < β) (hβ₁ : β < 1)
    (hV : 0 ≤ V) (hγ : 0 ≤ γ) (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ Q' : ℝ, 0 < Q' ∧ ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
      (P : AddSubgroup (C → ℝ)) (X : ℝ), 1 ≤ X →
      (∀ g ∈ P, ∀ x, envComponentLaplacian a C g x = 0) →
      (∀ (s R : ℝ), X ≤ s → s ≤ R → ∀ g : C → ℝ,
        componentBallL2 C 0 s g ≤ V * (R / s) ^ γ * componentBallL2 C 0 R g) →
      (∀ (R : ℝ), 2 * X ≤ R → ∀ g : C → ℝ, EnvHarmonicOnBall a C g R →
        ∃ w ∈ P, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (g - w) ≤
            H * (r / R) ^ ((k : ℝ) + β) * componentBallL2 C 0 R g) →
      (∀ w ∈ P, ∀ (r R : ℝ), X ≤ r → r ≤ R →
        componentBallL2 C 0 R w ≤ G * (R / r) ^ k * componentBallL2 C 0 r w) →
      ∀ (A : ℝ), 0 ≤ A → ∀ f : C → ℝ,
        (∀ r : ℝ, X ≤ r → ∃ v : C → ℝ, EnvHarmonicOnBall a C v r ∧
          componentBallL2 C 0 r (v - f) ≤ A * r ^ ((k : ℝ) + 1 - δ)) →
        ∃ u : C → ℝ, (∀ x, envComponentLaplacian a C u x = 0) ∧
          ∀ r : ℝ, X ≤ r → componentBallL2 C 0 r (u - f) ≤
            Q' * A * r ^ ((k : ℝ) + 1 - δ) := by
  classical
  obtain ⟨Q, hQ, hmain⟩ := exists_envCorrectedPolynomialLift k hδ hδ₁ hβ hβ₁ hV hγ hH hG
  let η : ℝ := (k : ℝ) + 1 - δ
  let Q' : ℝ := 1 + V * (3 : ℝ) ^ γ * Q * (3 : ℝ) ^ η
  have hQ' : 0 < Q' := by dsimp [Q']; positivity
  refine ⟨Q', hQ', ?_⟩
  intro a C P X hX hglobal hvolume happrox hgrowth A hA f hlocal
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hη : 0 ≤ η := by dsimp [η]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hR (j : ℕ) : X ≤ correctedLiftRadius X j := by
    have hp : (1 : ℝ) ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    dsimp [correctedLiftRadius]
    nlinarith [mul_nonneg hX₀.le (sub_nonneg.mpr hp)]
  choose v hvh hvb using (fun j : ℕ => hlocal (correctedLiftRadius X j) (hR j))
  let A' : ℝ := A * (3 * X) ^ η
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  have hscale (j : ℕ) : componentBallL2 C 0 (correctedLiftRadius X j) (v j - f) ≤
      A' * ((3 : ℝ) ^ η) ^ j := by
    have hp : (correctedLiftRadius X j) ^ η = (3 * X) ^ η * ((3 : ℝ) ^ η) ^ j := by
      dsimp only [correctedLiftRadius]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
        Real.rpow_mul_natCast (by norm_num)]
    calc
      componentBallL2 C 0 (correctedLiftRadius X j) (v j - f) ≤
          A * (correctedLiftRadius X j) ^ η := hvb j
      _ = A' * ((3 : ℝ) ^ η) ^ j := by rw [hp]; dsimp [A']; ring
  obtain ⟨u, hu, hubound⟩ := hmain a C P X hX hglobal hvolume happrox hgrowth
    A' hA' f v hvh hscale
  refine ⟨u, hu, ?_⟩
  intro r hr
  have hr₀ : 0 < r := hX₀.trans_le hr
  have hbound := componentBallL2_le_of_correctedLiftRadius C hX₀ hγ hV hη hQ.le hA'
    hvolume (u - f) hubound r hr
  have hp : (3 * X) ^ η * (r / X) ^ η = (3 : ℝ) ^ η * r ^ η := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have he : 3 * X * (r / X) = 3 * r := by field_simp
    rw [he, Real.mul_rpow (by norm_num) hr₀.le]
  calc
    componentBallL2 C 0 r (u - f) ≤ (V * (3 : ℝ) ^ γ * Q) * A' * (r / X) ^ η := hbound
    _ = (V * (3 : ℝ) ^ γ * Q * (3 : ℝ) ^ η) * A * r ^ η := by
      dsimp only [A']
      calc
        (V * (3 : ℝ) ^ γ * Q) * (A * (3 * X) ^ η) * (r / X) ^ η =
            (V * (3 : ℝ) ^ γ * Q) * A * ((3 * X) ^ η * (r / X) ^ η) := by ring
        _ = _ := by rw [hp]; ring
    _ ≤ Q' * A * r ^ η := by
      have hQle : V * (3 : ℝ) ^ γ * Q * (3 : ℝ) ^ η ≤ Q' := by dsimp [Q']; linarith
      gcongr

end Rigidity.Conductance
