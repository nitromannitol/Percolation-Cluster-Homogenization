import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicApproximationBalls

/-!
# The oscillation iteration with a weaker coarsening estimate
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

/-- A finite backward iteration of an inequality with coefficient one half. -/
private theorem le_of_half_step {F : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (n : ℕ) (hFn : 0 ≤ F n) (hstep : ∀ k < n, F k ≤ C + F (k + 1) / 2) :
    F 0 ≤ 2 * C + F n := by
  have h : ∀ a ≤ n, F (n - a) ≤ 2 * C + F n := by
    intro a
    induction a with
    | zero => intro _; simp only [Nat.sub_zero]; linarith
    | succ a ha =>
      intro hn
      have hlt : n - (a + 1) < n := by omega
      have hs := hstep (n - (a + 1)) hlt
      rw [show n - (a + 1) + 1 = n - a by omega] at hs
      have hprev := ha (show a ≤ n by omega)
      linarith only [hs, hprev, hFn]
  simpa only [Nat.sub_self] using h n le_rfl

/-- For the oscillation iteration it is sufficient to bound the coarsening error
by the inverse square root of the cube side. Above a deterministic scale the
normalized oscillation has contraction coefficient at most one half. -/
theorem coarseOscillation_le_of_half_power {Γ D : ℕ → ℝ} {K C : ℝ} {j n : ℕ}
    (hΓ : ∀ i, 0 ≤ Γ i) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hlarge : (54 * K) ^ 2 ≤ (3 : ℝ) ^ j) (hn : 2 ≤ n)
    (hstep : ∀ a < n, Γ (j + 3 * a) ≤ D (j + 3 * a) +
      K / √((3 : ℝ) ^ (j + 3 * a)) * Γ (j + 3 * (a + 1)))
    (hD : ∀ a < n, D (j + 3 * a) ≤ C * (3 : ℝ) ^ (j + 3 * a)) :
    Γ j ≤ 2 * C * (3 : ℝ) ^ j +
      (27 * K) ^ 2 * (Γ (j + 3 * n) / (3 : ℝ) ^ (j + 3 * n)) := by
  let L (a : ℕ) := (3 : ℝ) ^ (j + 3 * a)
  let F (a : ℕ) := Γ (j + 3 * a) / L a
  have hL (a : ℕ) : 0 < L a := by dsimp [L]; positivity
  have hF (a : ℕ) : 0 ≤ F a := div_nonneg (hΓ _) (hL a).le
  have hnext (a : ℕ) : L (a + 1) = 27 * L a := by
    dsimp [L]
    rw [show j + 3 * (a + 1) = 3 + (j + 3 * a) by omega, pow_add]
    norm_num
  have hs (a : ℕ) : 54 * K ≤ √(L a) := by
    apply (Real.le_sqrt (by positivity) (hL a).le).2
    exact hlarge.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  let ρ (a : ℕ) := 27 * K / √(L a)
  have hρ₀ (a : ℕ) : 0 ≤ ρ a := by dsimp [ρ]; positivity
  have hρ₁ (a : ℕ) : ρ a ≤ 1 / 2 := by
    dsimp only [ρ]
    rw [div_le_iff₀ (Real.sqrt_pos.2 (hL a))]
    linarith only [hs a]
  have hpoint (a : ℕ) (ha : a < n) : F a ≤ C + ρ a * F (a + 1) := by
    have hΓnext : Γ (j + 3 * (a + 1)) = 27 * L a * F (a + 1) := by
      dsimp only [F]
      rw [← hnext, mul_div_cancel₀ _ (hL (a + 1)).ne']
    have hh := (hstep a ha).trans (add_le_add (hD a ha) le_rfl)
    change Γ (j + 3 * a) ≤ C * L a + K / √(L a) * Γ (j + 3 * (a + 1)) at hh
    rw [hΓnext] at hh
    apply (div_le_iff₀ (hL a)).2
    change Γ (j + 3 * a) ≤ _
    have he : K / √(L a) * (27 * L a * F (a + 1)) = ρ a * F (a + 1) * L a := by
      dsimp only [ρ]
      ring
    rw [he] at hh
    linarith only [hh]
  have htail := le_of_half_step (F := fun a => F (a + 2)) hC (n - 2) (hF (n - 2 + 2)) (by
    intro k hk
    have h := hpoint (k + 2) (by omega)
    have hb := mul_le_mul_of_nonneg_right (hρ₁ (k + 2)) (hF (k + 2 + 1))
    rw [show k + 2 + 1 = k + 1 + 2 by omega] at h hb
    linarith only [h, hb])
  simp only [Nat.zero_add, Nat.sub_add_cancel hn] at htail
  have hF₁ := (hpoint 1 (by omega)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left htail (hρ₀ 1)))
  have hF₀ := (hpoint 0 (by omega)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hF₁ (hρ₀ 0)))
  have hprod : ρ 0 * ρ 1 ≤ 1 / 4 :=
    (mul_le_mul (hρ₁ 0) (hρ₁ 1) (hρ₀ 1) (by norm_num)).trans_eq (by norm_num)
  have hh : F 0 ≤ 2 * C + ρ 0 * ρ 1 * F n := by
    linarith only [hF₀, mul_le_mul_of_nonneg_right (hρ₁ 0) hC,
      mul_le_mul_of_nonneg_right hprod hC]
  have hρprod : ρ 0 * ρ 1 ≤ (27 * K) ^ 2 / L 0 := by
    have hL₀₁ : L 0 ≤ L 1 := by
      dsimp only [L]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hd : √(L 0) * √(L 0) ≤ √(L 0) * √(L 1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL₀₁) (Real.sqrt_nonneg _)
    rw [← sq, Real.sq_sqrt (hL 0).le] at hd
    dsimp only [ρ]
    rw [div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hL 0) hd
  have hfin := (div_le_iff₀ (hL 0)).1
    (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hρprod (hF n))))
  have he : (2 * C + (27 * K) ^ 2 / L 0 * F n) * L 0 =
      2 * C * L 0 + (27 * K) ^ 2 * F n := by
    field_simp [(hL 0).ne']
  rw [he] at hfin
  simpa only [F, L, Nat.mul_zero, Nat.add_zero] using hfin

/-- The cube-to-ball harmonic approximation only needs the half-power
coarsening bound. The larger radius separation gives two contraction steps
before the terminal oscillation, keeping the original approximation error. -/
theorem harmonicApproximation_of_cubes_of_half_power {d : ℕ} [NeZero d] {A L C₁ K α X₀ X R B : ℝ} {f : Vertex d → ℝ}
    {Γ : ℕ → ℝ} (hΓ0 : ∀ j, 0 ≤ Γ j) (hL : 1 ≤ L) (hLd : Real.sqrt d ≤ L) (hA : 118098 * L ≤ A)
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hα : 0 < α) (hX₀ : X₀ ≤ X) (hX1 : 1 ≤ X) (hXd : Real.sqrt d ≤ X)
    (hXlarge : (54 * K) ^ 2 ≤ X) (hXC : (ballCubeFactor d * C₁ *
      max (324 * cubeSlopeConst d A) ((27 * K) ^ 2 * (27 * L) ^ 2)) ^ (2 / α) ≤ X)
    (hB : 0 ≤ B)
    (H1 : ∀ m : ℕ, X₀ ≤ 3 ^ m → L * 3 ^ (m + 3) ≤ R →
      cubeHarmonicDist d m f ≤ C₁ / ((3 : ℝ) ^ m) ^ α * Γ (m + 3))
    (H2 : ∀ j : ℕ, X₀ ≤ 3 ^ j → L * 3 ^ (j + 3) ≤ R →
      Γ j ≤ cubeOsc d j f + K / √((3 : ℝ) ^ j) * Γ (j + 3))
    (H3 : ∀ j : ℕ, X₀ ≤ 3 ^ j → L * 3 ^ j ≤ R → R < 27 * L * 3 ^ j → Γ j ≤ R / 3 ^ j * B) :
    HarmonicApproximation (componentBallSeminorm (latticeComponent d) 0)
      (latticeHarmonicClass 0) (clusterConstants (latticeComponent d)) A (α / 2) X R (B / R)
      (fun x : latticeComponent d => f x.val) := by
  classical
  intro r hXr hrA
  have hr1 : 1 ≤ r := hX1.trans hXr
  have hr0 : 0 < r := by linarith
  have hL0 : 0 < L := by linarith
  have hA0 : 0 < A := by linarith
  have hRA : A * r ≤ R := by
    rw [le_div_iff₀ hA0] at hrA; linarith
  have hR0 : 0 < R := lt_of_lt_of_le (mul_pos hA0 hr0) hRA
  have h27 : ∀ k : ℕ, (3 : ℝ) ^ (3 * k) = 27 ^ k := fun k => by rw [pow_mul]; norm_num
  obtain ⟨m, hm1, hm2⟩ := exists_three_pow_near hr1
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  -- the ball `B_r` lies in `□_m` and contains `□_{m - (d + 2)}`
  have hsub : ∀ y : Vertex d,
      dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) < r →
        y ∈ triadicCubeFinset d m 0 := fun y hy => mem_cubeFinset_of_dist_lt (by linarith)
  have hj := dist_lt_of_mem_cubeFinset_sub hr0 (hXd.trans hXr) hm2
  have hdist0 := (ballDist_le_cubeHarmonicDist hsub hj f).trans
    (mul_le_mul_of_nonneg_right (sqrt_ratio_le_ballCubeFactor m) (cubeHarmonicDist_nonneg _ _))
  have hX₀m : X₀ ≤ 3 ^ m := by linarith
  have hKm : (54 * K) ^ 2 ≤ (3 : ℝ) ^ (m + 3) :=
    (hXlarge.trans (hXr.trans (by linarith [hm1]))).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hdom9 : L * 3 ^ (m + 9) ≤ R := by
    have e : (3 : ℝ) ^ (m + 9) = 19683 * 3 ^ m := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hm2.le (by positivity : (0 : ℝ) ≤ 19683 * L)
    have h2 := mul_le_mul_of_nonneg_right hA hr0.le
    linarith
  -- the number of steps of the iteration
  have hexn : ∃ n : ℕ, R < L * 3 ^ (m + 3 + 3 * (n + 1)) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / L / 3 ^ (m + 3)) (by norm_num : (1 : ℝ) < 27)
    refine ⟨n, ?_⟩
    have e : (3 : ℝ) ^ (m + 3 + 3 * (n + 1)) = 3 ^ (m + 3) * 27 ^ (n + 1) := by
      rw [pow_add, h27]
    rw [e]
    have h27n : (27 : ℝ) ^ n ≤ 27 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_div, div_lt_iff₀ (by positivity)] at hn
    have := mul_le_mul_of_nonneg_right h27n (by positivity : (0 : ℝ) ≤ L * 3 ^ (m + 3))
    linarith
  obtain ⟨n, hnspec, hnmin⟩ : ∃ n : ℕ, R < L * 3 ^ (m + 3 + 3 * (n + 1)) ∧
      ∀ k < n, ¬ R < L * 3 ^ (m + 3 + 3 * (k + 1)) :=
    ⟨Nat.find hexn, Nat.find_spec hexn, fun k hk => Nat.find_min hexn hk⟩
  have hn2 : 2 ≤ n := by
    by_contra hn
    have hpow : (3 : ℝ) ^ (m + 3 + 3 * (n + 1)) ≤ 3 ^ (m + 9) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hpow hL0.le).trans hdom9)) hnspec
  have hndom : L * 3 ^ (m + 3 + 3 * n) ≤ R := by
    have h := hnmin (n - 1) (by omega)
    push Not at h
    rwa [show n - 1 + 1 = n by omega] at h
  -- the iteration of Step 4 from `m + 3`
  have hPmono : ∀ i i', i ≤ i' → L * 3 ^ i' ≤ R → L * 3 ^ i ≤ R := fun i i' h hP' =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hL0.le) hP'
  -- the supremum of the slopes
  have hS := bddAbove_ballExcess_div (latticeComponent d) (clusterConstants (latticeComponent d))
    (fun x : latticeComponent d => f x.val) (a := A * r) (R := R) (mul_pos hA0 hr0)
  obtain ⟨S, hSdef⟩ : ∃ S, S = ⨆ s : Set.Icc (A * r) R,
      ballExcess (componentBallSeminorm (latticeComponent d) 0)
        (clusterConstants (latticeComponent d)) s (fun x : latticeComponent d => f x.val) / s :=
    ⟨_, rfl⟩
  have hSs : ∀ s : ℝ, A * r ≤ s → s ≤ R →
      ballExcess (componentBallSeminorm (latticeComponent d) 0)
        (clusterConstants (latticeComponent d)) s (fun x : latticeComponent d => f x.val) ≤
          s * S := by
    intro s hsA hsR
    have hspos : 0 < s := lt_of_lt_of_le (mul_pos hA0 hr0) hsA
    have h := le_ciSup hS ⟨s, hsA, hsR⟩
    rw [← hSdef] at h
    have h' : ballExcess (componentBallSeminorm (latticeComponent d) 0)
        (clusterConstants (latticeComponent d)) s (fun x : latticeComponent d => f x.val) / s ≤
          S := h
    rw [div_le_iff₀ hspos] at h'
    linarith
  have hS0 : 0 ≤ S := by
    have h := le_ciSup hS ⟨A * r, le_rfl, hRA⟩
    rw [← hSdef] at h
    exact (div_nonneg (ballExcess_nonneg _ _ _ _) (mul_pos hA0 hr0).le).trans h
  have hD : ∀ k < n, cubeOsc d (m + 3 + 3 * k) f ≤
      cubeSlopeConst d A * 3 ^ (m + 3 + 3 * k) * S := by
    intro k hk
    have hiR := hPmono (m + 3 + 3 * k) _ (by omega) hndom
    have h3i : (3 : ℝ) ^ m ≤ 3 ^ (m + 3 + 3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3iR : Real.sqrt d * 3 ^ (m + 3 + 3 * k) ≤ R :=
      (mul_le_mul_of_nonneg_right hLd (by positivity)).trans hiR
    exact cubeOsc_le_of_slope hA0 hr0 (hm1.trans h3i) hRA h3iR hS0 hSs
  have hRlt : R < 27 * L * 3 ^ (m + 3 + 3 * n) := by
    have e : (3 : ℝ) ^ (m + 3 + 3 * (n + 1)) = 27 * 3 ^ (m + 3 + 3 * n) := by
      rw [show m + 3 + 3 * (n + 1) = m + 3 + 3 * n + 3 by ring, pow_add]; ring
    rw [e] at hnspec; linarith
  have hG := H3 (m + 3 + 3 * n) (hX₀m.trans (pow_le_pow_right₀ (by norm_num) (by omega))) hndom
    hRlt
  let Lₙ := (3 : ℝ) ^ (m + 3 + 3 * n)
  have hLₙ : 0 < Lₙ := by dsimp [Lₙ]; positivity
  have htop : Γ (m + 3 + 3 * n) / Lₙ ≤ (27 * L) ^ 2 * (B / R) := by
    have hratio : R / Lₙ ≤ 27 * L := (div_le_iff₀ hLₙ).2 (by dsimp [Lₙ]; nlinarith only [hRlt])
    refine (div_le_div_of_nonneg_right hG hLₙ.le).trans ?_
    have he : R / Lₙ * B / Lₙ = (R / Lₙ) ^ 2 * (B / R) := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity)
  have hrec := coarseOscillation_le_of_half_power
    (D := fun i => cubeOsc d i f) (C := cubeSlopeConst d A * S) hΓ0 hK
    (mul_nonneg (cubeSlopeConst_nonneg d hA0.le) hS0) hKm hn2
    (fun i hi => H2 (m + 3 + 3 * i) (hX₀m.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) (hPmono _ _ (by omega) hndom))
    (fun i hi => (hD i hi).trans_eq (by ring))
  have hH1 := H1 m hX₀m (hPmono _ _ (by omega) hndom)
  have hΓ : Γ (m + 3) ≤ 2 * cubeSlopeConst d A * 3 ^ (m + 3) * S +
      ((27 * K) ^ 2 * (27 * L) ^ 2) * (B / R) := by
    linarith only [hrec, mul_le_mul_of_nonneg_left htop (sq_nonneg (27 * K))]
  have h3m3 : (3 : ℝ) ^ (m + 3) ≤ 162 * r := by
    have e : (3 : ℝ) ^ (m + 3) = 27 * 3 ^ m := by ring
    rw [e]; linarith
  have hrα : r ^ α ≤ ((3 : ℝ) ^ m) ^ α := Real.rpow_le_rpow hr0.le (by linarith) hα.le
  have hrαpos : 0 < r ^ α := Real.rpow_pos_of_pos hr0 α
  have hE0 : 0 ≤ B / R / r := by positivity
  have hcoef : C₁ / ((3 : ℝ) ^ m) ^ α ≤ C₁ / r ^ α := div_le_div_of_nonneg_left hC₁ hrαpos hrα
  have hBR : B / R = B / R / r * r := by
    rw [div_mul_cancel₀ _ hr0.ne']
  have hQ0 := cubeSlopeConst_nonneg d hA0.le
  have hΓ' : Γ (m + 3) ≤ 324 * cubeSlopeConst d A * r * S +
      ((27 * K) ^ 2 * (27 * L) ^ 2) * (B / R / r * r) := by
    have : 2 * cubeSlopeConst d A * 3 ^ (m + 3) * S ≤ 2 * cubeSlopeConst d A * (162 * r) * S := by
      gcongr
    rw [← hBR]
    linarith only [this, hΓ]
  have hfin := factor_mul_le_rpow (M₁ := 324 * cubeSlopeConst d A) (M₂ := ((27 * K) ^ 2 * (27 * L) ^ 2))
    (ballCubeFactor_nonneg d) hα hC₁ hr1 hS0 hE0 (by positivity) (hXC.trans hXr)
  rw [hSdef] at hfin
  calc ballDist (componentBallSeminorm (latticeComponent d) 0) (latticeHarmonicClass 0 r) r
        (fun x : latticeComponent d => f x.val)
      ≤ ballCubeFactor d * cubeHarmonicDist d m f := hdist0
    _ ≤ ballCubeFactor d * (C₁ / ((3 : ℝ) ^ m) ^ α * Γ (m + 3)) :=
        mul_le_mul_of_nonneg_left hH1 (ballCubeFactor_nonneg d)
    _ ≤ ballCubeFactor d * (C₁ / r ^ α * (324 * cubeSlopeConst d A * r * S +
          ((27 * K) ^ 2 * (27 * L) ^ 2) * (B / R / r * r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcoef hΓ' (hΓ0 _) (by positivity))
          (ballCubeFactor_nonneg d)
    _ = ballCubeFactor d * (C₁ / r ^ α * (324 * cubeSlopeConst d A * r * (⨆ s : Set.Icc (A * r) R,
          ballExcess (componentBallSeminorm (latticeComponent d) 0)
            (clusterConstants (latticeComponent d)) s (fun x : latticeComponent d => f x.val) / s) +
          ((27 * K) ^ 2 * (27 * L) ^ 2) * (B / R / r * r))) := by rw [hSdef]
    _ ≤ _ := hfin

end Rigidity.Proofs.Regularity
