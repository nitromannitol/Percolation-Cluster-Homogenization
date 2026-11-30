import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZeroHolds

/-!
# The order-zero mesoscopic excess on cluster balls

Subtracting a constant from a harmonic function preserves harmonicity. Applying
the order-zero decay after such a subtraction yields decay relative to the
constant excess on the larger ball.
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ}

/-- An order-zero estimate for functions gives a corresponding estimate for the constant excess. -/
theorem clusterBallVolumeL2_iInf_le_of_orderZeroDecay {ω : Configuration d}
    (C : OpenComponent ω) {κ K₁ r R : ℝ} (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hr1 : 1 ≤ r) (hR0 : 0 < R)
    (hcard : κ * R ^ d ≤ (componentEuclideanBall C 0 R).card)
    (hdecay : ∀ v : C → ℝ, IsHarmonicInBall C R v →
      ∃ c : ℝ, componentBallL2 C 0 r (v - fun _ => c) ≤
        K₁ * (r / R) * componentBallL2 C 0 R v)
    (u : C → ℝ) (hu : IsHarmonicInBall C R u) :
    (⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)) ≤
      (5 : ℝ) ^ d * K₁ * Real.sqrt (1 / κ) * (r / R) *
        (⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hfactor : 0 ≤ (5 : ℝ) ^ d * K₁ * Real.sqrt (1 / κ) * (r / R) := by positivity
  rw [Real.mul_iInf_of_nonneg hfactor]
  apply le_ciInf
  intro b
  have hb : IsHarmonicInBall C R (u - fun _ => b) := by
    intro x hx hnb
    rw [componentLaplacian_sub, hu x hx hnb]
    simp [componentLaplacian]
  obtain ⟨c, hcr⟩ := hdecay (u - fun _ => b) hb
  have he : (u - fun _ => b) - (fun _ => c) = u - (fun _ => b + c) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [he] at hcr
  calc
    (⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)) ≤
        clusterBallVolumeL2 C r (u - fun _ => b + c) := clusterBallVolumeL2_iInf_le C r u (b + c)
    _ ≤ 5 ^ d * componentBallL2 C 0 r (u - fun _ => b + c) :=
      clusterBallVolumeL2_le_five_pow C hr1 _
    _ ≤ 5 ^ d * (K₁ * (r / R) * componentBallL2 C 0 R (u - fun _ => b)) :=
      mul_le_mul_of_nonneg_left hcr (by positivity)
    _ ≤ 5 ^ d * (K₁ * (r / R) * (Real.sqrt (1 / κ) * clusterBallVolumeL2 C R (u - fun _ => b))) := by
      gcongr
      exact componentBallL2_le_of_card_pow C hR0 hκ hcard _
    _ = _ := by ring

private theorem exists_clusterBallDensity [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ κ s θ : ℝ, 0 < κ ∧ 0 < s ∧ 0 < θ ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          ∀ R : ℝ, X ω ≤ R →
            κ * R ^ d ≤ (componentEuclideanBall (uniqueInfiniteComponent h) 0 R).card := by
  have hθp : 0 < theta d p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨s, θ, hs, hθ, hdensity⟩ := exists_clusterCubeDensity_of_concentration hd p
    (cluster_density_concentration d hd p hpc hp1) (3 * Real.sqrt d + 3)
  obtain ⟨M, hMm, -, hMos, hMae⟩ := hdensity 0
  set a : ℝ := 6 * Real.sqrt d + 6 with hadef
  have ha : 1 ≤ a := by rw [hadef]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have ha0 : 0 < a := one_pos.trans_le ha
  set κ : ℝ := theta d p / 2 * (2 / a) ^ d with hκdef
  have hκ : 0 < κ := by
    rw [hκdef]
    exact mul_pos (div_pos hθp (by norm_num)) (pow_pos (div_pos (by norm_num) ha0) d)
  have hconst := isOsBond_const (d := d) (p := p) one_pos hs
  have hc : (0 : ℝ) < 1 * 3 ^ (1 / s) := by positivity
  have hM1os := IsOsBond.max hs hθ hc hMm measurable_const hMos hconst
  let L : Configuration d → ℝ := fun ω => a * max (M ω) 1
  have hLm : Measurable L := (hMm.max measurable_const).const_mul a
  have hL1 : ∀ ω, 1 ≤ L ω := fun ω =>
    ha.trans (le_mul_of_one_le_right ha0.le (le_max_right _ _))
  have hθL : 0 < a * (max θ (1 * 3 ^ (1 / s)) * (4 : ℝ) ^ (1 / s)) :=
    mul_pos ha0 (mul_pos (hθ.trans_le (le_max_left _ _)) (by positivity))
  refine ⟨κ, s, _, hκ, hs, hθL, L, hLm, hL1, IsOsBond.const_mul ha0 hM1os, ?_⟩
  filter_upwards [hMae] with ω hM
  intro h R hR
  have hR' : (6 * Real.sqrt d + 6) * max (M ω) 1 ≤ R := hR
  rw [hκdef, hadef]
  exact card_ball_ge_of_clusterCubeDensity_pow (uniqueInfiniteComponent h)
    (div_nonneg hθp.le (by norm_num)) (hM h) hR'


/-- Linear decay of the order-zero cluster excess for Armstrong and Dario, Lemma 7.3. -/
theorem mesoscopicDegreeZeroAt_holds [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ s θ K : ℝ, 0 < s ∧ 0 < θ ∧ 0 < K ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          ∀ R : ℝ, 2 * X ω ≤ R → ∀ u : uniqueInfiniteComponent h → ℝ,
            IsHarmonicInBall (uniqueInfiniteComponent h) R u →
            ∀ r : ℝ, X ω ≤ r → r ≤ R / 2 →
              (⨅ a : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) r (u - fun _ => a)) ≤
                K * (r / R) *
                  (⨅ a : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) R (u - fun _ => a)) := by
  obtain ⟨s₁, θ₁, K₁, hs₁, hθ₁, hK₁, Y, hYm, hY0, hYi, hYe, hYae⟩ :=
    orderZeroDecay_of_cubeHarmonicApproximation hd (cubeHarmonicApproximation_holds hd) p hpc hp1
  have hYos : IsOsBond d p Y s₁ θ₁ := by
    have he : (fun ω => Real.exp (Real.rpow (max (Y ω / θ₁) 0) s₁)) =
        fun ω => Real.exp (Real.rpow (Y ω / θ₁) s₁) := by
      funext ω
      rw [max_eq_left (div_nonneg (hY0 ω) hθ₁.le)]
    refine ⟨?_, ?_⟩
    · rw [he]
      exact hYi
    · rw [he]
      exact hYe
  obtain ⟨κ, s₂, θL, hκ, hs₂, hθL, L, hLm, hL1, hLos, hLae⟩ :=
    exists_clusterBallDensity hd hpc hp1
  obtain ⟨θ, hθ, hXos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₁ hs₂ hθ₁ hθL
    hYm hLm hYos hLos
  let X : Configuration d → ℝ := fun ω => max (Y ω) (L ω)
  have hX1 : ∀ ω, 1 ≤ X ω := fun ω =>
    (hL1 ω).trans (le_max_right _ _)
  refine ⟨min s₁ s₂, θ, 5 ^ d * K₁ * Real.sqrt (1 / κ), lt_min hs₁ hs₂, hθ, by positivity,
    X, hYm.max hLm, hX1, hXos, ?_⟩
  filter_upwards [hYae, hLae] with ω hY hL
  intro h R hR u hu r hr hrR
  let C := uniqueInfiniteComponent h
  have hr1 : 1 ≤ r := (hX1 ω).trans hr
  have hR0 : 0 < R := by linarith [hX1 ω]
  have hYle : Y ω ≤ X ω := le_max_left _ _
  have hXR : X ω ≤ R := by linarith [hX1 ω]
  have hLle : L ω ≤ R := (le_max_right (Y ω) (L ω)).trans hXR
  have hcard : κ * R ^ d ≤ (componentEuclideanBall C 0 R).card := hL h R hLle
  obtain ⟨_, hYdecay⟩ := hY
  apply clusterBallVolumeL2_iInf_le_of_orderZeroDecay C hκ hK₁ hr1 hR0 hcard _ u hu
  intro v hv
  have hYR : 2 * Y ω ≤ R := by linarith
  obtain ⟨c, hc⟩ := hYdecay h R hYR v hv
  exact ⟨c, hc r (hYle.trans hr) hrR⟩

end Rigidity.Proofs.Regularity
