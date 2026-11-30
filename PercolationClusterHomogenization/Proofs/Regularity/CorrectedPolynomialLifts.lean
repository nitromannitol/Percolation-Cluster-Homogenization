import PercolationClusterHomogenization.Proofs.Regularity.CorrectedApproximationSums
import PercolationClusterHomogenization.Proofs.Regularity.GlobalHarmonicLimit
import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallExcess

/-!
# Global harmonic lifts from local polynomial approximations

Geometric decay of approximation errors gives a globally harmonic lift with the same
subleading growth rate.
-/

namespace Rigidity.Proofs.Regularity

open Finset Filter LatticeProb LatticeProb.Percolation
open scoped Topology

variable {d : ℕ} {ω : Configuration d}

/-- The geometric radii used for the local-to-global construction. -/
def correctedLiftRadius (X : ℝ) (j : ℕ) : ℝ := 3 * X * 3 ^ j

private theorem correctedLiftRadius_pos {X : ℝ} (hX : 0 < X) (j : ℕ) :
    0 < correctedLiftRadius X j := by
  dsimp [correctedLiftRadius]
  positivity

private theorem correctedLiftRadius_succ (X : ℝ) (j : ℕ) :
    correctedLiftRadius X (j + 1) = 3 * correctedLiftRadius X j := by
  simp only [correctedLiftRadius, pow_succ]
  ring

private theorem correctedLiftRadius_tendsto {X : ℝ} (hX : 0 < X) :
    Tendsto (correctedLiftRadius X) atTop atTop := by
  change Tendsto (fun j : ℕ => 3 * X * (3 : ℝ) ^ j) atTop atTop
  exact (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).const_mul_atTop
      (show 0 < 3 * X by positivity)


/-- Geometrically controlled corrections of local harmonic functions admit a global limit. -/
theorem exists_globalHarmonic_of_corrected_approximations (C : OpenComponent ω)
    (P : AddSubgroup (C → ℝ)) (X : ℝ) (hX : 0 < X)
    (v w : ℕ → C → ℝ) (f : C → ℝ) (A Pbound Tbound : ℕ → ℝ) {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb₀ : 0 ≤ b) (hb : b < 1)
    (hPbound : ∀ j, 0 ≤ Pbound j) (hTbound : ∀ j, 0 ≤ Tbound j)
    (hglobal : ∀ g ∈ P, ∀ x, componentLaplacian C g x = 0)
    (hv : ∀ j, HarmonicOnBall C (v j) (correctedLiftRadius X j))
    (hw : ∀ j, w j ∈ P)
    (hV : ∀ j, componentBallL2 C 0 (correctedLiftRadius X j) (v j - f) ≤ A j)
    (hPast : ∀ j i : ℕ, i < j →
      componentBallL2 C 0 (correctedLiftRadius X j) (w i) ≤ Pbound j * a ^ (j - 1 - i))
    (hLater : ∀ j i : ℕ, j ≤ i →
      componentBallL2 C 0 (correctedLiftRadius X j) (v (i + 1) - v i - w i) ≤
        Tbound j * b ^ (i - j)) :
    ∃ u : C → ℝ, (∀ x, componentLaplacian C u x = 0) ∧ ∀ j : ℕ,
      componentBallL2 C 0 (correctedLiftRadius X j) (u - f) ≤
        A j + Pbound j / (1 - a) + Tbound j / (1 - b) := by
  classical
  let N : ℕ → AddGroupSeminorm (C → ℝ) := fun j =>
    componentBallSeminorm C 0 (correctedLiftRadius X j)
  let U : ℕ → C → ℝ := fun n => v n - ∑ i ∈ range n, w i
  have hsum (n : ℕ) : (∑ i ∈ range n, w i) ∈ P := P.sum_mem fun i _ => hw i
  have hR := correctedLiftRadius_tendsto hX
  have hlocal (x : C) : ∀ᶠ n : ℕ in atTop, componentLaplacian C (U n) x = 0 := by
    filter_upwards [hR.eventually_gt_atTop
      (dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) + 1)] with n hn
    have hx : x ∈ componentEuclideanBall C 0 (correctedLiftRadius X n) := by
      rw [mem_componentEuclideanBall]
      linarith
    have hnb : ∀ y : C, (componentGraph C).Adj x y →
        y ∈ componentEuclideanBall C 0 (correctedLiftRadius X n) := by
      intro y hxy
      rw [mem_componentEuclideanBall]
      have hadj : (openGraph ω).Adj x.val y.val := hxy
      have hdist := dist_le_one_of_lattice_adj_general (openGraph_le ω hadj)
      have ht := dist_triangle (latticeEuclideanEmbedding y.val)
        (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d))
      linarith
    dsimp [U]
    rw [componentLaplacian_sub, hv n x hx hnb, hglobal _ (hsum n) x, sub_zero]
  have hB : ∀ j n : ℕ, j ≤ n →
      componentBallL2 C 0 (correctedLiftRadius X j) (U n - f) ≤
        A j + Pbound j / (1 - a) + Tbound j / (1 - b) := by
    intro j n hjn
    exact seminorm_corrected_approximations_le N v w f A Pbound Tbound
      ha₀ ha hb₀ hb hPbound hTbound hV hPast hLater j n hjn
  exact exists_globalHarmonic_of_ball_bounds C U f (correctedLiftRadius X)
    (fun j => A j + Pbound j / (1 - a) + Tbound j / (1 - b)) hR hlocal hB


private theorem correctedLiftRadius_le {X : ℝ} (hX : 0 ≤ X) {i j : ℕ} (hij : i ≤ j) :
    correctedLiftRadius X i ≤ correctedLiftRadius X j := by
  dsimp only [correctedLiftRadius]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) (by positivity)

private theorem correctedLiftRadius_eq_mul_pow (X : ℝ) {i j : ℕ} (hij : i ≤ j) :
    correctedLiftRadius X j = correctedLiftRadius X i * 3 ^ (j - i) := by
  have he : (3 : ℝ) ^ j = 3 ^ i * 3 ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  change 3 * X * (3 : ℝ) ^ j = (3 * X * (3 : ℝ) ^ i) * 3 ^ (j - i)
  rw [he]
  ring

private theorem correctedLiftRadius_div_rpow {X : ℝ} (hX : 0 < X) {i j : ℕ}
    (hij : i ≤ j) (z : ℝ) :
    (correctedLiftRadius X i / correctedLiftRadius X j) ^ z =
      ((3 : ℝ) ^ z)⁻¹ ^ (j - i) := by
  have hri : correctedLiftRadius X i ≠ 0 := (correctedLiftRadius_pos hX i).ne'
  have hr : correctedLiftRadius X i / correctedLiftRadius X j = ((3 : ℝ) ^ (j - i))⁻¹ := by
    rw [correctedLiftRadius_eq_mul_pow X hij]
    field_simp
  rw [hr, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num), mul_comm,
    Real.rpow_mul_natCast (by norm_num), inv_pow]

private theorem correctedLiftRadius_div_third {X : ℝ} (hX : 0 < X) {i j : ℕ} (hij : i < j) :
    correctedLiftRadius X j / (correctedLiftRadius X i / 3) =
      9 * (3 : ℝ) ^ (j - 1 - i) := by
  have hri : correctedLiftRadius X i ≠ 0 := (correctedLiftRadius_pos hX i).ne'
  have he : j - i = (j - 1 - i) + 1 := by omega
  rw [correctedLiftRadius_eq_mul_pow X (Nat.le_of_lt hij), he, pow_succ]
  field_simp
  ring

/-- Local approximations to a target with subleading growth admit a global harmonic lift. -/
theorem exists_correctedPolynomialLift
    (k : ℕ) {δ β V γ H G : ℝ}
    (_hδ : 0 < δ) (hδ₁ : δ < 1) (hβ : 1 - δ < β) (hβ₁ : β < 1)
    (hV : 0 ≤ V) (_hγ : 0 ≤ γ) (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {d : ℕ} (ω : Configuration d) (C : OpenComponent ω)
      (P : AddSubgroup (C → ℝ)) (X : ℝ), 1 ≤ X →
      (∀ g ∈ P, ∀ x, componentLaplacian C g x = 0) →
      (∀ (s R : ℝ), X ≤ s → s ≤ R → ∀ g : C → ℝ,
        componentBallL2 C 0 s g ≤ V * (R / s) ^ γ * componentBallL2 C 0 R g) →
      (∀ (R : ℝ), 2 * X ≤ R → ∀ g : C → ℝ, HarmonicOnBall C g R →
        ∃ w ∈ P, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (g - w) ≤
            H * (r / R) ^ ((k : ℝ) + β) * componentBallL2 C 0 R g) →
      (∀ w ∈ P, ∀ (r R : ℝ), X ≤ r → r ≤ R →
        componentBallL2 C 0 R w ≤ G * (R / r) ^ k * componentBallL2 C 0 r w) →
      ∀ (A : ℝ), 0 ≤ A → ∀ (f : C → ℝ) (v : ℕ → C → ℝ),
      (∀ j, HarmonicOnBall C (v j) (correctedLiftRadius X j)) →
      (∀ j, componentBallL2 C 0 (correctedLiftRadius X j) (v j - f) ≤
        A * ((3 : ℝ) ^ ((k : ℝ) + 1 - δ)) ^ j) →
      ∃ u : C → ℝ, (∀ x, componentLaplacian C u x = 0) ∧
        ∀ j, componentBallL2 C 0 (correctedLiftRadius X j) (u - f) ≤
          Q * A * ((3 : ℝ) ^ ((k : ℝ) + 1 - δ)) ^ j := by
  classical
  let b : ℝ := (3 : ℝ) ^ ((k : ℝ) + 1 - δ)
  let t : ℝ := (3 : ℝ) ^ ((k : ℝ) + β)
  let a : ℝ := (3 : ℝ) ^ k / b
  let z : ℝ := b / t
  let E : ℝ := V * (3 : ℝ) ^ γ * b + 1
  let F : ℝ := V * (3 : ℝ) ^ γ + H
  let P₀ : ℝ := G * (9 : ℝ) ^ k * F * E / b
  let T₀ : ℝ := E * (H + 1 + G * (3 : ℝ) ^ k * F)
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have hq : (3 : ℝ) ^ k < b := by
    dsimp only [b]
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hbt : b < t := by
    dsimp only [b, t]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have ha : a < 1 := (div_lt_one hb₀).2 hq
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hz : z < 1 := (div_lt_one ht₀).2 hbt
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  let Q := 1 + P₀ / (1 - a) + T₀ / (1 - z)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q, hQ, ?_⟩
  intro d ω C P X hX hglobal hvolume happrox hgrowth A hA f v hv hV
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
  have hRg (j : ℕ) : HarmonicOnBall C (v (j + 1) - v j) (R j) :=
    ((hv (j + 1)).mono (hRmono (Nat.le_succ j))).sub (hv j)
  have hNsub (s : ℝ) (u v : C → ℝ) : N s (u - v) ≤ N s u + N s v := by
    rw [sub_eq_add_neg]
    exact (map_add_le_add (N s) _ _).trans (by rw [map_neg_eq_map])
  have hinc (j : ℕ) : N (R j) (v (j + 1) - v j) ≤ E * A * b ^ j := by
    have hstep := hvolume (R j) (R (j + 1)) (by have := hRthird j; linarith)
      (hRmono (Nat.le_succ j)) (v (j + 1) - f)
    have hratio : R (j + 1) / R j = 3 := by rw [hRsucc]; field_simp [ne_of_gt (hR₀ j)]
    rw [hratio] at hstep
    have h₁ := hstep.trans (mul_le_mul_of_nonneg_left (hV (j + 1)) (by positivity))
    have h₂ := hV j
    have he : v (j + 1) - v j = (v (j + 1) - f) - (v j - f) := by abel
    rw [he]
    have ht := hNsub (R j) (v (j + 1) - f) (v j - f)
    change N (R j) (v (j + 1) - f) ≤ V * (3 : ℝ) ^ γ * (A * b ^ (j + 1)) at h₁
    change N (R j) (v j - f) ≤ A * b ^ j at h₂
    rw [pow_succ] at h₁
    dsimp only [E]
    nlinarith only [ht, h₁, h₂]
  have hwexists (j : ℕ) : ∃ w ∈ P, ∀ r : ℝ, X ≤ r → r ≤ R j / 2 →
      N r ((v (j + 1) - v j) - w) ≤ H * (r / R j) ^ ((k : ℝ) + β) *
        N (R j) (v (j + 1) - v j) :=
    happrox (R j) (hRtwo j) (v (j + 1) - v j) (hRg j)
  choose w hwP hw using hwexists
  have hexp : 0 ≤ (k : ℝ) + β := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hwthird (j : ℕ) : N (R j / 3) (w j) ≤ F * E * A * b ^ j := by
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
  have hwdiag (j : ℕ) : N (R j) (w j) ≤ G * (3 : ℝ) ^ k * (F * E * A * b ^ j) := by
    have h := hgrowth (w j) (hwP j) (R j / 3) (R j) (hRthird j) (by linarith [hR₀ j])
    have he : R j / (R j / 3) = 3 := by field_simp [ne_of_gt (hR₀ j)]
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hwthird j) (by positivity))
  have hPast : ∀ j i : ℕ, i < j → N (R j) (w i) ≤
      (P₀ * A * b ^ j) * a ^ (j - 1 - i) := by
    intro j i hij
    have hthird : R i / 3 ≤ R j := (by linarith [hR₀ i] : R i / 3 ≤ R i).trans
      (hRmono (Nat.le_of_lt hij))
    have hg := hgrowth (w i) (hwP i) (R i / 3) (R j) (hRthird i) hthird
    rw [show R j / (R i / 3) = 9 * (3 : ℝ) ^ (j - 1 - i) from
      correctedLiftRadius_div_third hX₀ hij] at hg
    have h₁ := mul_le_mul_of_nonneg_left (hwthird i)
      (show 0 ≤ G * (9 * (3 : ℝ) ^ (j - 1 - i)) ^ k by positivity)
    have he : G * (9 * (3 : ℝ) ^ (j - 1 - i)) ^ k * (F * E * A * b ^ i) =
        (P₀ * A * b ^ j) * a ^ (j - 1 - i) := by
      have hj : j = i + (j - 1 - i) + 1 := by omega
      have hp : ((3 : ℝ) ^ (j - 1 - i)) ^ k = ((3 : ℝ) ^ k) ^ (j - 1 - i) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hbpow : b ^ j = b ^ i * b ^ (j - 1 - i) * b := by
        calc
          b ^ j = b ^ (i + (j - 1 - i) + 1) := congrArg (fun n : ℕ => b ^ n) hj
          _ = _ := by rw [pow_succ, pow_add]
      dsimp only [P₀, a]
      rw [mul_pow, hp, hbpow, div_pow]
      field_simp
    exact hg.trans (h₁.trans_eq he)
  have hLater : ∀ j i : ℕ, j ≤ i → N (R j) (v (i + 1) - v i - w i) ≤
      (T₀ * A * b ^ j) * z ^ (i - j) := by
    intro j i hji
    by_cases hji' : j = i
    · subst j
      simp only [Nat.sub_self, pow_zero, mul_one]
      have he : v (i + 1) - v i - w i = (v (i + 1) - v i) - w i := rfl
      rw [he]
      have h := hNsub (R i) (v (i + 1) - v i) (w i)
      have hD := hwdiag i
      dsimp only [T₀]
      have hp : 0 ≤ E * H * A * b ^ i := by positivity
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
      have he : H * (t⁻¹) ^ (i - j) * (E * A * b ^ i) =
          (H * E * A * b ^ j) * z ^ (i - j) := by
        have hi : i = j + (i - j) := by omega
        have hbpow : b ^ i = b ^ j * b ^ (i - j) := by
          rw [← pow_add, ← hi]
        dsimp only [z]
        rw [hbpow, div_pow, inv_pow]
        ring
      have h₂ : (H * E * A * b ^ j) * z ^ (i - j) ≤
          (T₀ * A * b ^ j) * z ^ (i - j) := by
        gcongr
      exact hl.trans (h₁.trans_eq he |>.trans h₂)
  obtain ⟨u, hu, hbound⟩ := exists_globalHarmonic_of_corrected_approximations C P X hX₀ v w f
    (fun j => A * b ^ j) (fun j => P₀ * A * b ^ j) (fun j => T₀ * A * b ^ j)
    ha₀ ha hz₀ hz (fun _ => by positivity) (fun _ => by positivity)
    hglobal hv hwP hV hPast hLater
  refine ⟨u, hu, fun j => ?_⟩
  have he : A * b ^ j + (P₀ * A * b ^ j) / (1 - a) +
      (T₀ * A * b ^ j) / (1 - z) = Q * A * b ^ j := by
    dsimp [Q]
    ring
  exact (hbound j).trans_eq he

/-- A bound on the geometric radii extends to every radius at least the base scale. -/
theorem componentBallL2_le_of_correctedLiftRadius (C : OpenComponent ω)
    {X γ V η K A : ℝ} (hX : 0 < X) (hγ : 0 ≤ γ) (hV : 0 ≤ V)
    (hη : 0 ≤ η) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hvolume : ∀ (s R : ℝ), X ≤ s → s ≤ R → ∀ g : C → ℝ,
      componentBallL2 C 0 s g ≤ V * (R / s) ^ γ * componentBallL2 C 0 R g)
    (f : C → ℝ)
    (hscales : ∀ j, componentBallL2 C 0 (correctedLiftRadius X j) f ≤
      K * A * ((3 : ℝ) ^ η) ^ j) :
    ∀ r : ℝ, X ≤ r → componentBallL2 C 0 r f ≤
      (V * (3 : ℝ) ^ γ * K) * A * (r / X) ^ η := by
  intro r hr
  have hr₀ : 0 < r := hX.trans_le hr
  have hrx : 1 ≤ r / X := (one_le_div hX).2 hr
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hrx (by norm_num : (1 : ℝ) < 3)
  have hlower : r ≤ correctedLiftRadius X j := by
    have h := (div_lt_iff₀ hX).1 hj'
    dsimp [correctedLiftRadius]
    rw [pow_succ] at h
    nlinarith
  have hupper : correctedLiftRadius X j ≤ 3 * r := by
    have h := (le_div_iff₀ hX).1 hj
    dsimp [correctedLiftRadius]
    nlinarith
  have hratio : correctedLiftRadius X j / r ≤ 3 := (div_le_iff₀ hr₀).2 hupper
  have hratio₀ : 0 ≤ correctedLiftRadius X j / r :=
    div_nonneg (correctedLiftRadius_pos hX j).le hr₀.le
  have hp := Real.rpow_le_rpow hratio₀ hratio hγ
  have hpow : ((3 : ℝ) ^ η) ^ j = ((3 : ℝ) ^ j) ^ η := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
  have hpower : ((3 : ℝ) ^ η) ^ j ≤ (r / X) ^ η := by
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) hj hη
  have h₁ := hvolume r (correctedLiftRadius X j) hr hlower f
  have h₂ := hscales j
  have hn : 0 ≤ componentBallL2 C 0 (correctedLiftRadius X j) f :=
    apply_nonneg (componentBallSeminorm C 0 _) _
  have hKA : 0 ≤ K * A := mul_nonneg hK hA
  calc
    componentBallL2 C 0 r f ≤ V * (correctedLiftRadius X j / r) ^ γ *
        componentBallL2 C 0 (correctedLiftRadius X j) f := h₁
    _ ≤ V * (3 : ℝ) ^ γ * componentBallL2 C 0 (correctedLiftRadius X j) f := by
      gcongr
    _ ≤ V * (3 : ℝ) ^ γ * (K * A * ((3 : ℝ) ^ η) ^ j) := by
      gcongr
    _ ≤ V * (3 : ℝ) ^ γ * (K * A * (r / X) ^ η) := by
      gcongr
    _ = (V * (3 : ℝ) ^ γ * K) * A * (r / X) ^ η := by ring

/-- Uniform local approximations at every radius have a globally harmonic lift with the
same power-law growth. -/
theorem exists_correctedPolynomialLift_all_radii
    (k : ℕ) {δ β V γ H G : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hβ : 1 - δ < β) (hβ₁ : β < 1)
    (hV : 0 ≤ V) (hγ : 0 ≤ γ) (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ Q' : ℝ, 0 < Q' ∧ ∀ {d : ℕ} (ω : Configuration d) (C : OpenComponent ω)
      (P : AddSubgroup (C → ℝ)) (X : ℝ), 1 ≤ X →
      (∀ g ∈ P, ∀ x, componentLaplacian C g x = 0) →
      (∀ (s R : ℝ), X ≤ s → s ≤ R → ∀ g : C → ℝ,
        componentBallL2 C 0 s g ≤ V * (R / s) ^ γ * componentBallL2 C 0 R g) →
      (∀ (R : ℝ), 2 * X ≤ R → ∀ g : C → ℝ, HarmonicOnBall C g R →
        ∃ w ∈ P, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (g - w) ≤
            H * (r / R) ^ ((k : ℝ) + β) * componentBallL2 C 0 R g) →
      (∀ w ∈ P, ∀ (r R : ℝ), X ≤ r → r ≤ R →
        componentBallL2 C 0 R w ≤ G * (R / r) ^ k * componentBallL2 C 0 r w) →
      ∀ (A : ℝ), 0 ≤ A → ∀ f : C → ℝ,
        (∀ r : ℝ, X ≤ r → ∃ v : C → ℝ, HarmonicOnBall C v r ∧
          componentBallL2 C 0 r (v - f) ≤ A * r ^ ((k : ℝ) + 1 - δ)) →
        ∃ u : C → ℝ, (∀ x, componentLaplacian C u x = 0) ∧
          ∀ r : ℝ, X ≤ r → componentBallL2 C 0 r (u - f) ≤
            Q' * A * r ^ ((k : ℝ) + 1 - δ) := by
  classical
  obtain ⟨Q, hQ, hmain⟩ := exists_correctedPolynomialLift k hδ hδ₁ hβ hβ₁ hV hγ hH hG
  let η : ℝ := (k : ℝ) + 1 - δ
  let Q' : ℝ := 1 + V * (3 : ℝ) ^ γ * Q * (3 : ℝ) ^ η
  have hQ' : 0 < Q' := by dsimp [Q']; positivity
  refine ⟨Q', hQ', ?_⟩
  intro d ω C P X hX hglobal hvolume happrox hgrowth A hA f hlocal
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
  obtain ⟨u, hu, hubound⟩ := hmain ω C P X hX hglobal hvolume happrox hgrowth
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

end Rigidity.Proofs.Regularity
