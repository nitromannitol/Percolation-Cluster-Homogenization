import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumComparison

/-!
# Rates for the comparison of the discrete and the continuum solutions

Three elementary ingredients of the assembly of Theorem 1 with the continuum homogenized
solution:
* a normalized power bound `normalizedPower m U r G ≤ A`, `r > 2`, gives
  `∫_S G² ≤ (3^{dm})^{2/r} A² |S|^{1 − 2/r}` on every set `S ⊆ U` of finite measure;
* Hölder's inequality for the squared edge differences of a lattice function inside an integer
  cube, over a subset of its points;
* with `l = ⌊κ m/8⌋` and `0 < κ ≤ 1`: `81^l (3^l/3^m)^κ ≤ 3^{-κm/4}` and `9^{-l} ≤ 9·3^{-κm/4}`.
-/

open Finset MeasureTheory LatticeProb LatticeHC
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

/-- **Square integrals from a normalized power bound.** -/
theorem setIntegral_sq_le_of_normalizedPower_le {m : ℕ} {U S : Set (Point d)} (hSU : S ⊆ U)
    (hSfin : volume S ≠ ⊤) {G : Point d → ℝ} (hG : AEStronglyMeasurable G (volume.restrict S))
    {r : ℝ} (hr : 2 < r) {A : ℝ} (hA : 0 ≤ A) (h : normalizedPower m U r G ≤ ENNReal.ofReal A) :
    ∫ x in S, G x ^ 2 ≤ ((3 : ℝ) ^ (d * m)) ^ (2 / r) * A ^ 2 * (volume S).toReal ^ (1 - 2 / r) := by
  have hr0 : 0 < r := by linarith
  have hl := lintegral_rpow_le_of_normalizedPower_le hr0 hA h
  have hlS : ∫⁻ x in S, ENNReal.ofReal (|G x| ^ r) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (d * m) * A ^ r) :=
    (lintegral_mono_set hSU).trans hl
  have h1 := setIntegral_sq_le_of_lintegral_rpow hSfin hG hr (by positivity) hlS
  refine h1.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA,
    show r * (2 / r) = 2 by field_simp, Real.rpow_two]

/-- A normalized power bound with a volume bound. -/
theorem setIntegral_sq_le_of_volume_le {m : ℕ} {U S : Set (Point d)} (hSU : S ⊆ U)
    (hSfin : volume S ≠ ⊤) {G : Point d → ℝ} (hG : AEStronglyMeasurable G (volume.restrict S))
    {r : ℝ} (hr : 2 < r) {A : ℝ} (hA : 0 ≤ A) (h : normalizedPower m U r G ≤ ENNReal.ofReal A)
    {V : ℝ} (hvol : (volume S).toReal ≤ V) :
    ∫ x in S, G x ^ 2 ≤ ((3 : ℝ) ^ (d * m)) ^ (2 / r) * A ^ 2 * V ^ (1 - 2 / r) := by
  have hβ : 0 ≤ 1 - 2 / r := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  refine (setIntegral_sq_le_of_normalizedPower_le hSU hSfin hG hr hA h).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol hβ)
    (by positivity)

/-- `N^{2/r} A² N^{1 − 2/r} = N A²`. -/
theorem cube_factor_eq {N A r : ℝ} (hN : 0 < N) :
    N ^ (2 / r) * A ^ 2 * N ^ (1 - 2 / r) = N * A ^ 2 := by
  have h : N ^ (2 / r) * N ^ (1 - 2 / r) = N := by
    rw [← Real.rpow_add hN, show 2 / r + (1 - 2 / r) = 1 by ring, Real.rpow_one]
  calc N ^ (2 / r) * A ^ 2 * N ^ (1 - 2 / r) = (N ^ (2 / r) * N ^ (1 - 2 / r)) * A ^ 2 := by
        ring
    _ = N * A ^ 2 := by rw [h]

/-- `N^{2/r} A² (c ρ N)^{1 − 2/r} ≤ c ρ^κ N A²` for `c ≥ 1`, `0 < ρ ≤ 1`, `κ ≤ 1 − 2/r`. -/
theorem layer_factor_le {N A r κ ρ c : ℝ} (hN : 0 < N) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc : 1 ≤ c) (hr : 2 < r) (hκ : κ ≤ 1 - 2 / r) :
    N ^ (2 / r) * A ^ 2 * (c * ρ * N) ^ (1 - 2 / r) ≤ c * ρ ^ κ * N * A ^ 2 := by
  have hβ1 : 1 - 2 / r ≤ 1 := by
    have : 0 ≤ 2 / r := by positivity
    linarith
  have hc0 : 0 ≤ c := by linarith
  rw [Real.mul_rpow (by positivity) hN.le, Real.mul_rpow hc0 hρ0.le]
  have hNN : N ^ (2 / r) * N ^ (1 - 2 / r) = N := by
    rw [← Real.rpow_add hN, show 2 / r + (1 - 2 / r) = 1 by ring, Real.rpow_one]
  have hcc : c ^ (1 - 2 / r) ≤ c := by
    calc c ^ (1 - 2 / r) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc hβ1
      _ = c := Real.rpow_one c
  have hρκ : ρ ^ (1 - 2 / r) ≤ ρ ^ κ := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hκ
  calc N ^ (2 / r) * A ^ 2 * (c ^ (1 - 2 / r) * ρ ^ (1 - 2 / r) * N ^ (1 - 2 / r))
      = (N ^ (2 / r) * N ^ (1 - 2 / r)) * (c ^ (1 - 2 / r) * ρ ^ (1 - 2 / r)) * A ^ 2 := by
        ring
    _ = N * (c ^ (1 - 2 / r) * ρ ^ (1 - 2 / r)) * A ^ 2 := by rw [hNN]
    _ ≤ N * (c * ρ ^ κ) * A ^ 2 := by
        gcongr
    _ = c * ρ ^ κ * N * A ^ 2 := by ring

/-- **Hölder's inequality for edge differences on a subset.** -/
theorem sum_edge_sq_le_card_rpow (Q : IntegerCube d) {S : Finset (Vertex d)}
    (hS : S ⊆ Q.vertices) (g : Vertex d → ℝ) {t : ℝ} (ht : 2 ≤ t) :
    ∑ y ∈ S, ∑ j : Fin d,
        (if y + unit j ∈ Q.vertices then (g (y + unit j) - g y) ^ 2 else 0) ≤
      ((#S * d : ℕ) : ℝ) ^ (1 - 2 / t) * (∑ x ∈ Q.vertices, ∑ j : Fin d,
        (if x + unit j ∈ Q.vertices then |g (x + unit j) - g x| ^ t else 0)) ^ (2 / t) := by
  classical
  have ht0 : 0 < t := by linarith
  set G : Vertex d × Fin d → ℝ := fun q =>
    if q.1 + unit q.2 ∈ Q.vertices then g (q.1 + unit q.2) - g q.1 else 0 with hG
  have h := sum_sq_le_card_rpow_mul_sum_rpow (S := S ×ˢ (Finset.univ : Finset (Fin d)))
    (T := Q.vertices ×ˢ (Finset.univ : Finset (Fin d)))
    (Finset.product_subset_product hS (subset_refl _)) G ht
  have e1 : ∑ q ∈ S ×ˢ (Finset.univ : Finset (Fin d)), G q ^ 2 =
      ∑ y ∈ S, ∑ j : Fin d,
        (if y + unit j ∈ Q.vertices then (g (y + unit j) - g y) ^ 2 else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hG]
    split_ifs <;> simp
  have e2 : ∑ q ∈ Q.vertices ×ˢ (Finset.univ : Finset (Fin d)), |G q| ^ t =
      ∑ x ∈ Q.vertices, ∑ j : Fin d,
        (if x + unit j ∈ Q.vertices then |g (x + unit j) - g x| ^ t else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hG]
    split_ifs
    · rfl
    · rw [abs_zero, Real.zero_rpow ht0.ne']
  have e3 : (#(S ×ˢ (Finset.univ : Finset (Fin d))) : ℝ) = ((#S * d : ℕ) : ℝ) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [e1, e2, e3] at h
  exact h

/-- **The rate.** With `l = ⌊κ m/8⌋`, `0 < κ ≤ 1`: `81^l (3^l/3^m)^κ ≤ 3^{-κm/4}`. -/
theorem rate_layer_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (m : ℕ) :
    (81 : ℝ) ^ ⌊κ / 8 * m⌋₊ * ((3 : ℝ) ^ ⌊κ / 8 * m⌋₊ / (3 : ℝ) ^ m) ^ κ ≤
      (3 : ℝ) ^ (-(κ / 4 * m)) := by
  have hlr : ((⌊κ / 8 * (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ κ / 8 * m := Nat.floor_le (by positivity)
  generalize ⌊κ / 8 * (m : ℝ)⌋₊ = l at hlr ⊢
  have h81 : (81 : ℝ) ^ l = (3 : ℝ) ^ (4 * (l : ℝ)) := by
    rw [show (4 * (l : ℝ)) = ((4 * l : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    norm_num
  have hq : ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ = (3 : ℝ) ^ (κ * ((l : ℝ) - m)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [h81, hq, ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_left hlr (show (0 : ℝ) ≤ 4 + κ by linarith),
    mul_nonneg hκ0.le hm, mul_nonneg (mul_nonneg (sub_nonneg.2 hκ1) hκ0.le) hm]

/-- **The rate for the far shells.** With `l = ⌊κ m/8⌋`: `9^{-l} ≤ 9·3^{-κm/4}`. -/
theorem rate_shell_le (κ : ℝ) (m : ℕ) :
    ((1 : ℝ) / 9) ^ ⌊κ / 8 * m⌋₊ ≤ 9 * (3 : ℝ) ^ (-(κ / 4 * m)) := by
  have hlr : κ / 8 * m < ((⌊κ / 8 * (m : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  generalize ⌊κ / 8 * (m : ℝ)⌋₊ = l at hlr ⊢
  have e : ((1 : ℝ) / 9) ^ l = (3 : ℝ) ^ (-(2 * (l : ℝ))) := by
    rw [show (-(2 * (l : ℝ))) = -((2 * l : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, pow_mul, one_div_pow, one_div]
    norm_num
  have e9 : (9 : ℝ) * (3 : ℝ) ^ (-(κ / 4 * m)) = (3 : ℝ) ^ (2 - κ / 4 * m) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
    norm_num
  rw [e, e9]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

end Rigidity.Dirichlet
