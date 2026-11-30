import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHMeyers

/-!
# Meyers estimate with a fixed moment of the cell sizes

Apply Gehring's lemma to the arithmetic mean of the energy on each cell. In the transfer
back to the energy, a cell of volume `N` then costs only `N^(ε/2)` when the target
exponent is `1 + ε/2`. Hölder's inequality requires a side-length moment of order at
most `2d`.
-/

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb LatticeProb.Percolation

variable {d : ℕ}

private noncomputable def cellMean (s : Vertex d → ℕ) (G : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  avg (cube (s x) x) G

private theorem cellMean_nonneg (s : Vertex d → ℕ) {G : Vertex d → ℝ}
    (hG : ∀ x, 0 ≤ G x) (x : Vertex d) : 0 ≤ cellMean s G x :=
  div_nonneg (Finset.sum_nonneg fun z _ => hG z) (Nat.cast_nonneg _)

private theorem cellMean_eq_of_mem {s : Vertex d → ℕ}
    (hcell : ∀ x, ∀ z ∈ cube (s x) x, s z = s x) (G : Vertex d → ℝ)
    {x z : Vertex d} (hz : z ∈ cube (s x) x) :
    cellMean s G z = cellMean s G x := by
  unfold cellMean
  rw [hcell x z hz, cube_eq_of_mem hz]

private theorem sum_cellMean_eq_sum {s : Vertex d → ℕ}
    (hcell : ∀ x, ∀ z ∈ cube (s x) x, s z = s x) {T : Finset (Vertex d)}
    (hT : ∀ z ∈ T, cube (s z) z ⊆ T) (G : Vertex d → ℝ) :
    ∑ z ∈ T, cellMean s G z = ∑ z ∈ T, G z := by
  exact (sum_eq_sum_avg (fun z => cube (s z) z) (fun z _ => mem_cube_self _ z) hT
    (fun z _ z' hz' => by rw [hcell z z' hz', cube_eq_of_mem hz']) G).symm

private theorem cellMean_rpow_le {s : Vertex d → ℕ} {G : Vertex d → ℝ}
    (hG : ∀ x, 0 ≤ G x) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (x : Vertex d) :
    cellMean s (fun z => G z ^ θ) x ≤ (cellMean s G x) ^ θ := by
  have h1 : 1 ≤ 1 / θ := (le_div_iff₀ hθ).2 (by linarith)
  have hJ := avg_rpow_le_avg_rpow (S := cube (s x) x) ⟨x, mem_cube_self _ x⟩
    (h := fun z => G z ^ θ) (fun z _ => Real.rpow_nonneg (hG z) _) h1
  have hpow : ∀ z, (G z ^ θ) ^ (1 / θ) = G z := by
    intro z
    rw [← Real.rpow_mul (hG z), mul_one_div_cancel hθ.ne', Real.rpow_one]
  simp only [hpow] at hJ
  have h0 := cellMean_nonneg s (fun z => Real.rpow_nonneg (hG z) θ) x
  have hJ' : (cellMean s (fun z => G z ^ θ) x) ^ (1 / θ) ≤ cellMean s G x := hJ
  have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hJ' hθ.le
  rwa [← Real.rpow_mul h0, one_div_mul_cancel hθ.ne', Real.rpow_one] at h

/-- The arithmetic cell means inherit the reverse Hölder inequality with a larger cube. -/
private theorem reverse_holder_cellMean {s : Vertex d → ℕ}
    (hcell : ∀ x, ∀ z ∈ cube (s x) x, s z = s x)
    (hnb : ∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) {G : Vertex d → ℝ} (hG : ∀ x, 0 ≤ G x)
    {θ A₀ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA₀ : 1 ≤ A₀) {Ω : Finset (Vertex d)}
    (hRH : ∀ k y, s y ≤ k → enl 1 k y ⊆ Ω →
      avg (cube k y) G ≤ A₀ * avg (enl 1 k y) (fun x => G x ^ θ) ^ (1 / θ))
    (k : ℕ) (y : Vertex d) (hΩ : enl 2 k y ⊆ Ω) :
    avg (cube k y) (cellMean s G) ≤ A₀ * ((3 : ℝ) ^ (2 * d)) ^ (1 / θ) *
      avg (enl 2 k y) (fun x => (cellMean s G x) ^ θ) ^ (1 / θ) := by
  let F := cellMean s G
  let W : Vertex d → ℝ := fun x => (F x) ^ θ
  have hF0 (x : Vertex d) : 0 ≤ F x := cellMean_nonneg s hG x
  have hW0 (x : Vertex d) : 0 ≤ W x := Real.rpow_nonneg (hF0 x) _
  have h1θ : 0 ≤ 1 / θ := by positivity
  have hA₀0 : 0 ≤ A₀ := zero_le_one.trans hA₀
  have havg0 : 0 ≤ avg (enl 2 k y) W :=
    div_nonneg (Finset.sum_nonneg fun x _ => hW0 x) (Nat.cast_nonneg _)
  change avg (cube k y) F ≤ A₀ * ((3 : ℝ) ^ (2 * d)) ^ (1 / θ) * avg (enl 2 k y) W ^ (1 / θ)
  rcases Nat.lt_or_ge k (s y) with hlt | hge
  · have hconst : ∀ z ∈ cube k y, F z = F y := fun z hz =>
      cellMean_eq_of_mem hcell G (cube_mono hlt.le y hz)
    have hL : avg (cube k y) F = F y := by
      unfold avg
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (card_cube_pos k y).ne'
    have henl : ((enl 2 k y).card : ℝ) = (3 : ℝ) ^ (2 * d) * (cube k y).card := by
      rw [card_enl_eq, ← pow_mul]
    have hsub : ∑ z ∈ cube k y, W z ≤ ∑ z ∈ enl 2 k y, W z :=
      Finset.sum_le_sum_of_subset_of_nonneg (cube_subset_enl 2 k y) fun z _ _ => hW0 z
    have hWC : ∀ z ∈ cube k y, W z = W y := fun z hz => congrArg (fun v : ℝ => v ^ θ) (hconst z hz)
    rw [Finset.sum_congr rfl hWC, Finset.sum_const, nsmul_eq_mul] at hsub
    have hfy : W y ≤ (3 : ℝ) ^ (2 * d) * avg (enl 2 k y) W := by
      have hQ : (0 : ℝ) < (cube k y).card := card_cube_pos k y
      unfold avg
      rw [henl, show (3 : ℝ) ^ (2 * d) * ((∑ z ∈ enl 2 k y, W z) /
          ((3 : ℝ) ^ (2 * d) * (cube k y).card)) =
          (∑ z ∈ enl 2 k y, W z) / (cube k y).card by field_simp]
      exact (le_div_iff₀ hQ).2 (by simpa only [mul_comm] using hsub)
    rw [hL]
    have h := Real.rpow_le_rpow (hW0 y) hfy h1θ
    change (F y ^ θ) ^ (1 / θ) ≤ _ at h
    rw [← Real.rpow_mul (hF0 y), mul_one_div_cancel hθ.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) havg0] at h
    have he : 0 ≤ ((3 : ℝ) ^ (2 * d)) ^ (1 / θ) * avg (enl 2 k y) W ^ (1 / θ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg havg0 _)
    exact h.trans ((le_mul_of_one_le_left he hA₀).trans_eq (by ring))
  · have hsmall : ∀ w ∈ cube k y, s w ≤ k := by
      intro w hw
      by_contra hlt
      have h := hcell w y (cube_mono (not_le.1 hlt).le w (mem_cube_comm.mp hw))
      omega
    have hunion : ∀ z ∈ cube k y, cube (s z) z ⊆ cube k y := fun z hz => by
      rw [← cube_eq_of_mem hz]
      exact cube_mono (hsmall z hz) z
    have hL : avg (cube k y) F = avg (cube k y) G := by
      unfold avg
      rw [sum_cellMean_eq_sum hcell hunion G]
    have hsub12 : enl 1 k y ⊆ enl 2 k y := box_mono _ (halfSide_mono (by omega))
    let T := (enl 2 k y).filter (fun z => (cube (s z) z ∩ enl 1 k y).Nonempty)
    have hTunion : ∀ z ∈ T, cube (s z) z ⊆ T := by
      intro z hz w hw
      have hz' := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨cell_subset_enl_two hcell hnb hge hz' hw, ?_⟩
      rw [hcell z w hw, cube_eq_of_mem hw]
      exact hz'
    have hT1 : enl 1 k y ⊆ T := fun w hw =>
      Finset.mem_filter.mpr ⟨hsub12 hw, ⟨w, Finset.mem_inter.mpr ⟨mem_cube_self _ w, hw⟩⟩⟩
    have hsum : ∑ z ∈ enl 1 k y, G z ^ θ ≤ ∑ z ∈ enl 2 k y, W z := by
      calc
        _ ≤ ∑ z ∈ T, G z ^ θ :=
          Finset.sum_le_sum_of_subset_of_nonneg hT1 fun z _ _ => Real.rpow_nonneg (hG z) _
        _ = ∑ z ∈ T, cellMean s (fun x => G x ^ θ) z := (sum_cellMean_eq_sum hcell hTunion _).symm
        _ ≤ ∑ z ∈ T, W z := Finset.sum_le_sum fun z _ => cellMean_rpow_le hG hθ hθ1 z
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => hW0 z
    have henl1 : ((enl 2 k y).card : ℝ) = (3 : ℝ) ^ d * (enl 1 k y).card := by
      rw [card_enl, card_enl, show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_pow, mul_comm]
    have hA1 : avg (enl 1 k y) (fun x => G x ^ θ) ≤ (3 : ℝ) ^ d * avg (enl 2 k y) W := by
      unfold avg
      rw [henl1, show (3 : ℝ) ^ d * ((∑ z ∈ enl 2 k y, W z) /
          ((3 : ℝ) ^ d * (enl 1 k y).card)) =
          (∑ z ∈ enl 2 k y, W z) / (enl 1 k y).card by field_simp]
      exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    have hA10 : 0 ≤ avg (enl 1 k y) (fun x => G x ^ θ) :=
      div_nonneg (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hG z) _) (Nat.cast_nonneg _)
    have h3d : (3 : ℝ) ^ d ≤ (3 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hL]
    calc
      _ ≤ A₀ * avg (enl 1 k y) (fun x => G x ^ θ) ^ (1 / θ) := hRH k y hge (hsub12.trans hΩ)
      _ ≤ A₀ * ((3 : ℝ) ^ (2 * d) * avg (enl 2 k y) W) ^ (1 / θ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA10
          (hA1.trans (mul_le_mul_of_nonneg_right h3d havg0)) h1θ) hA₀0
      _ = _ := by rw [Real.mul_rpow (by positivity) havg0, mul_assoc]

private theorem cellMean_pow_le_of_one_le {s : Vertex d → ℕ} {G : Vertex d → ℝ}
    (hG : ∀ x, 0 ≤ G x) {a : ℝ} (ha : 1 ≤ a) (x : Vertex d) :
    cellMean s (fun z => G z ^ a) x ≤
      (cellMean s G x) ^ a * ((cube (s x) x).card : ℝ) ^ (a - 1) := by
  let Q := cube (s x) x
  let J := ∑ z ∈ Q, G z
  have hJ : 0 ≤ J := Finset.sum_nonneg fun z _ => hG z
  have hN : (0 : ℝ) < Q.card := card_cube_pos _ _
  have ha' : 0 ≤ a - 1 := by linarith
  have hsum : ∑ z ∈ Q, G z ^ a ≤ J ^ a := by
    have hpt : ∀ z ∈ Q, G z ^ a ≤ G z * J ^ (a - 1) := by
      intro z hz
      have hle : G z ≤ J := Finset.single_le_sum (fun y _ => hG y) hz
      have hp := Real.rpow_le_rpow (hG z) hle ha'
      have he : G z ^ a = G z * G z ^ (a - 1) := by
        rw [← Real.rpow_one_add' (hG z) (by linarith : 1 + (a - 1) ≠ 0)]
        congr 1
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hp (hG z)
    calc
      _ ≤ ∑ z ∈ Q, G z * J ^ (a - 1) := Finset.sum_le_sum hpt
      _ = _ := by
        rw [← Finset.sum_mul]
        change J * J ^ (a - 1) = J ^ a
        rw [← Real.rpow_one_add' hJ (by linarith : 1 + (a - 1) ≠ 0)]
        congr 1
        ring
  unfold cellMean avg
  change (∑ z ∈ Q, G z ^ a) / Q.card ≤ (J / Q.card) ^ a * (Q.card : ℝ) ^ (a - 1)
  calc
    _ ≤ J ^ a / Q.card := div_le_div_of_nonneg_right hsum hN.le
    _ = _ := by
      rw [Real.div_rpow hJ hN.le, Real.rpow_sub_one hN.ne']
      field_simp

/-- Meyers' estimate with the dimension-dependent cell moment `2d`.
The two averaging regions are unions of cells. -/
theorem meyers_triadic_fixed_cell_moment (hd : 1 ≤ d) {A₀ : ℝ} (hA₀ : 1 ≤ A₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℝ, 0 ≤ K →
      ∀ (n : ℕ) (x₀ : Vertex d) (G : Vertex d → ℝ) (s : Vertex d → ℕ), (∀ x, 0 ≤ G x) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ z ∈ cube n x₀, cube (s z) z ⊆ cube n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          avg (cube k y) G ≤
            A₀ * avg (enl 1 k y) (fun x => G x ^ ((d : ℝ) / (d + 1))) ^ (((d : ℝ) + 1) / d)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => G x ^ (1 + ε / 2)) ≤ C * K ^ η * avg (enl 1 n x₀) G ^ (1 + ε / 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set θ : ℝ := (d : ℝ) / (d + 1) with hθdef
  have hθ0 : 0 < θ := div_pos hd' (by linarith)
  have hθ1 : θ < 1 := by
    rw [hθdef, div_lt_one (by linarith)]
    linarith
  have hinv : 1 / θ = ((d : ℝ) + 1) / d := by rw [hθdef, one_div_div]
  have h1θ : 0 < 1 / θ := one_div_pos.mpr hθ0
  set A : ℝ := A₀ * ((3 : ℝ) ^ (2 * d)) ^ (1 / θ) with hAdef
  have hA : 1 ≤ A := by
    have h1 : 1 ≤ ((3 : ℝ) ^ (2 * d)) ^ (1 / θ) :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) h1θ.le
    nlinarith
  obtain ⟨ε, hε0, hε1, CG, hCG0, hGeh⟩ := gehring_triadic (d := d) hθ0 hθ1 hA (j := 2) (by norm_num)
  have hεne : ε ≠ 0 := hε0.ne'
  have h1εne : 1 + ε ≠ 0 := by positivity
  have h2εne : 1 + ε / 2 ≠ 0 := by positivity
  set p : ℝ := (1 + ε) / (1 + ε / 2) with hp
  set q : ℝ := 2 * (1 + ε) / ε with hq
  have hp1 : 1 < p := by
    rw [hp, one_lt_div (by linarith)]
    linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    rw [hp, hq, inv_div, inv_div]
    field_simp
    ring
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  refine ⟨ε, hε0, 1 / q, one_div_pos.2 hq0, CG ^ (1 / p),
    Real.rpow_nonneg hCG0 _, ?_⟩
  intro K hK n x₀ G s hG hcell hnb hΩcell hinner hRH hmom
  let g := cellMean s G
  have hg0 (x : Vertex d) : 0 ≤ g x := cellMean_nonneg s hG x
  -- Step 1: the reverse Hölder inequality for `g` with enlargement `9□'`
  have hRH' : ∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
      avg (cube k y) G ≤ A₀ * avg (enl 1 k y) (fun x => G x ^ θ) ^ (1 / θ) := by
    intro k y hk hsub
    rw [hinv]
    exact hRH k y hk hsub
  have hRHg : ∀ k y, enl 2 k y ⊆ enl 1 n x₀ →
      avg (cube k y) g ≤ A * avg (enl 2 k y) (fun x => g x ^ θ) ^ (1 / θ) :=
    fun k y hsub => reverse_holder_cellMean hcell hnb hG hθ0 hθ1.le hA₀ hRH' k y hsub
  -- Step 2: Gehring's lemma for `g`
  have hgeh := hGeh n x₀ g hg0 hRHg
  set a := avg (enl 1 n x₀) G with ha
  have hΩpos : (0 : ℝ) < (enl 1 n x₀).card := by
    rw [card_enl]
    positivity
  have ha0 : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun x _ => hG x) hΩpos.le
  have hgΩ : avg (enl 1 n x₀) g ≤ a := by
    unfold avg
    exact le_of_eq (congrArg (fun v : ℝ => v / (enl 1 n x₀).card)
      (sum_cellMean_eq_sum hcell hΩcell G))
  have hgΩ0 : 0 ≤ avg (enl 1 n x₀) g :=
    div_nonneg (Finset.sum_nonneg fun x _ => hg0 x) hΩpos.le
  have hQpos : (0 : ℝ) < (cube n x₀).card := card_cube_pos n x₀
  have h1ε : 0 ≤ 1 + ε := by linarith
  have hsumg : ∑ x ∈ cube n x₀, g x ^ (1 + ε) ≤ (cube n x₀).card * (CG * a ^ (1 + ε)) := by
    have h1 : avg (cube n x₀) (fun x => g x ^ (1 + ε)) ≤ CG * a ^ (1 + ε) :=
      hgeh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgΩ0 hgΩ h1ε) hCG0)
    rw [avg, div_le_iff₀ hQpos] at h1
    linarith
  let w : Vertex d → ℝ := fun x => ((cube (s x) x).card : ℝ) ^ (ε / 2)
  have hw0 (x : Vertex d) : 0 ≤ w x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsumW : ∑ x ∈ cube n x₀, G x ^ (1 + ε / 2) ≤
      ∑ x ∈ cube n x₀, g x ^ (1 + ε / 2) * w x := by
    rw [← sum_cellMean_eq_sum hcell hinner (fun x => G x ^ (1 + ε / 2))]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := cellMean_pow_le_of_one_le (s := s) hG (by linarith : 1 ≤ 1 + ε / 2) x
    change _ ≤ cellMean s G x ^ (1 + ε / 2) * ((cube (s x) x).card : ℝ) ^ (ε / 2)
    simpa only [show 1 + ε / 2 - 1 = ε / 2 by ring] using h
  have hHold := Real.inner_le_Lp_mul_Lq_of_nonneg (cube n x₀) hpq
    (f := fun x => g x ^ (1 + ε / 2)) (g := w) (fun x _ => Real.rpow_nonneg (hg0 x) _)
    (fun x _ => hw0 x)
  have hpow1 : ∀ x, (g x ^ (1 + ε / 2)) ^ p = g x ^ (1 + ε) := by
    intro x
    rw [← Real.rpow_mul (hg0 x)]
    congr 1
    rw [hp]
    field_simp
  have hpow2 (x : Vertex d) : w x ^ q ≤ ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) := by
    dsimp only [w]
    rw [← Real.rpow_mul (Nat.cast_nonneg _), card_cube, ← Real.rpow_natCast ((3 : ℝ) ^ s x) d,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((3 : ℝ) ^ s x) (2 * d)]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_
    have he : ε / 2 * q = 1 + ε := by rw [hq]; field_simp
    rw [he]
    push_cast
    nlinarith
  simp only [hpow1] at hHold
  have hwSum : ∑ x ∈ cube n x₀, w x ^ q ≤ K * (cube n x₀).card :=
    (Finset.sum_le_sum fun x _ => hpow2 x).trans hmom
  have hsumG : ∑ x ∈ cube n x₀, G x ^ (1 + ε / 2) ≤
      ((cube n x₀).card * (CG * a ^ (1 + ε))) ^ (1 / p) * (K * (cube n x₀).card) ^ (1 / q) := by
    calc ∑ x ∈ cube n x₀, G x ^ (1 + ε / 2)
        ≤ ∑ x ∈ cube n x₀, g x ^ (1 + ε / 2) * w x := hsumW
      _ ≤ (∑ x ∈ cube n x₀, g x ^ (1 + ε)) ^ (1 / p) *
            (∑ x ∈ cube n x₀, w x ^ q) ^ (1 / q) := hHold
      _ ≤ ((cube n x₀).card * (CG * a ^ (1 + ε))) ^ (1 / p) *
            (K * (cube n x₀).card) ^ (1 / q) := by
          refine mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
            Real.rpow_nonneg (hg0 x) _) hsumg (one_div_pos.mpr hp0).le)
            (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (by positivity) _)
              hwSum (one_div_pos.mpr hq0).le) (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
                Real.rpow_nonneg (by positivity) _) _)
            (Real.rpow_nonneg (mul_nonneg hQpos.le (mul_nonneg hCG0 (Real.rpow_nonneg ha0 _))) _)
  -- the powers of `|□|` and of `a`
  have hexp : (1 + ε) * (1 / p) = 1 + ε / 2 := by
    rw [hp]
    field_simp
  have hpq' : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]
    exact hpq.inv_add_inv_eq_one
  have hfinal : ((cube n x₀).card * (CG * a ^ (1 + ε))) ^ (1 / p) * (K * (cube n x₀).card) ^ (1 / q)
      = (cube n x₀).card * (CG ^ (1 / p) * K ^ (1 / q) * a ^ (1 + ε / 2)) := by
    rw [Real.mul_rpow hQpos.le (mul_nonneg hCG0 (Real.rpow_nonneg ha0 _)),
      Real.mul_rpow hCG0 (Real.rpow_nonneg ha0 _), Real.mul_rpow hK hQpos.le,
      ← Real.rpow_mul ha0, hexp]
    have hQ : ((cube n x₀).card : ℝ) ^ (1 / p) * ((cube n x₀).card : ℝ) ^ (1 / q) =
        (cube n x₀).card := by
      rw [← Real.rpow_add hQpos, hpq', Real.rpow_one]
    calc ((cube n x₀).card : ℝ) ^ (1 / p) * (CG ^ (1 / p) * a ^ (1 + ε / 2)) *
          (K ^ (1 / q) * ((cube n x₀).card : ℝ) ^ (1 / q))
        = (((cube n x₀).card : ℝ) ^ (1 / p) * ((cube n x₀).card : ℝ) ^ (1 / q)) *
            (CG ^ (1 / p) * K ^ (1 / q) * a ^ (1 + ε / 2)) := by ring
      _ = (cube n x₀).card * (CG ^ (1 / p) * K ^ (1 / q) * a ^ (1 + ε / 2)) := by rw [hQ]
  rw [hfinal] at hsumG
  rw [avg, div_le_iff₀ hQpos]
  linarith

end Rigidity.Proofs.Cluster

namespace Rigidity.Proofs.Cluster.GeneralDim

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

variable {d : ℕ}

/-- The reverse Hölder partition gives the cluster Meyers estimate with a cell moment of order
`2d`. -/
theorem meyers_rh_fixed_cell_moment (hd : 1 ≤ d) (A₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : Configuration d) (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (n : ℕ)
        (x₀ : Vertex d) (s : Vertex d → ℕ),
        (∀ a ∈ U₀, ∀ b, (openGraph ω).Adj a b → b ∈ enl 1 n x₀ → b ∈ U₀) →
        (∀ a ∈ U₀, a ∈ enl 1 n x₀ → (∀ b, (openGraph ω).Adj a b → b ∈ U₀) →
          openLaplacian ω u a = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ z ∈ cube n x₀, cube (s z) z ⊆ cube n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood A₀ ω) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy ω U₀ u x ^ (1 + ε / 2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy ω U₀ u) ^ (1 + ε / 2) := by
  have hA : (1 : ℝ) ≤ 3 ^ (d + 1) * max 1 A₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
  obtain ⟨ε, hε, η, _, C, hC, hM⟩ := meyers_triadic_fixed_cell_moment hd hA
  refine ⟨ε, hε, fun K hK => ⟨C * K ^ η, mul_nonneg hC (Real.rpow_nonneg hK _), ?_⟩⟩
  intro ω U₀ u n x₀ s hcl hu hcell hnb hΩ hinner hcubes hmom
  refine hM K hK n x₀ _ s (fun x => clusterEnergy_nonneg _ _ _ x) hcell hnb hΩ hinner ?_ hmom
  intro k y hk hsub
  exact avg_clusterEnergy_le_of_rhGood hd (fun a ha b hadj hb => hcl a ha b hadj (hsub hb))
    (fun a ha haE hall => hu a ha (hsub haE) hall) (hcubes k y hk hsub)

end Rigidity.Proofs.Cluster.GeneralDim
