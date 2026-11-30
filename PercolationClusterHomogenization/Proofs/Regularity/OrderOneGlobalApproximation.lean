import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderOneHolds
import PercolationClusterHomogenization.Proofs.Regularity.ContinuumBallExcess
import PercolationClusterHomogenization.Proofs.Regularity.InfiniteClusterBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quantitative affine approximation of globally harmonic functions
-/

namespace Rigidity.Proofs.Regularity

open Finset Filter MeasureTheory LatticeProb LatticeProb.Percolation
open Rigidity.External Rigidity.Proofs.S2
open scoped Topology

variable {d : ℕ}

/-- Armstrong–Dario, Theorem 2 (i) at degree one, for one supercritical bond law. -/
theorem orderOneGlobalApproximation_holds [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ s δ θ K : ℝ, 0 < s ∧ 0 < δ ∧ 0 < θ ∧ 0 < K ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          let C := uniqueInfiniteComponent h
          (∀ r : ℝ, X ω ≤ r → (componentEuclideanBall C 0 r).Nonempty) ∧
          ∀ u : C → ℝ, u ∈ harmonicGrowthSpace C 1 →
            ∃ a : ℝ, ∃ q : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, X ω ≤ r →
              componentBallL2 C 0 r
                (fun x => u x - (continuumAffineFun a q : EuclideanSpace ℝ (Fin d) → ℝ) (latticeEuclideanEmbedding x.val)) ≤
                K * r ^ (-δ) * continuumBallSeminorm (0 : EuclideanSpace ℝ (Fin d)) r
                  (continuumAffineFun a q) := by
  obtain ⟨s, δ, θ, K, hs, hδ, hθ, hK, Y, hYm, -, hYos, hQuant⟩ :=
    correctorSublinearL2At_holds hd hpc hp1
  have hOrder := armstrongDarioOrderZero_holds
  unfold LatticeProb.External.ArmstrongDarioOrderZero at hOrder
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hConst⟩ := hOrder d hd p hpc hp1
  have hQual := GeneralDim.supercriticalBondCorrectorInput_holds d hd p hpc hp1
  obtain ⟨θ', hθ', hXos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs hs hθ
    (by positivity : 0 < (1 : ℝ) * 3 ^ (1 / s)) hYm measurable_const hYos
    (isOsBond_const (d := d) (p := p) one_pos hs)
  let X₀ (ω : Configuration d) := max (Y ω) 1
  have hX₀os : IsOsBond d p X₀ s θ' := by
    simpa only [min_self] using hXos
  obtain ⟨sD, θD, _, _, hsD, hθD, _, _, hDensity⟩ :=
    infiniteCluster_ballVolume_capDensity hd p hpc hp1
  obtain ⟨Z, hZm, _, hZos, hZ⟩ := hDensity 0
  obtain ⟨Θ, hΘ, hScale⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs hsD hθ' hθD
    (hYm.max measurable_const) hZm hX₀os hZos
  let X (ω : Configuration d) := max (X₀ ω) (Z ω)
  have hX₀ (ω : Configuration d) : X₀ ω ≤ X ω := le_max_left _ _
  let K' := 4 * (2 : ℝ) ^ d * (d : ℝ) * K + 1
  refine ⟨min s sD, δ, Θ, K', lt_min hs hsD, hδ, hΘ, by dsimp [K']; positivity,
    X, (hYm.max measurable_const).max hZm, fun ω => (le_max_right (Y ω) 1).trans (hX₀ ω),
    hScale, ?_⟩
  filter_upwards [hQuant, hQual, hConst, hZ] with ω hQ hE hL hD
  intro h
  dsimp only
  refine ⟨fun r hr => ?_, ?_⟩
  · have hrZ : Z ω ≤ r := (le_max_right (X₀ ω) (Z ω)).trans hr
    exact Finset.card_pos.1 ((hD h r).2 r hrZ le_rfl).1
  intro u hu
  let C := uniqueInfiniteComponent h
  obtain ⟨q, hqu, -⟩ := (hE h).2 u hu
  obtain ⟨v, hv, hvr⟩ := hQ h q
  let f := componentSlope C q
  have hu₀ : componentL2Subpolynomial C 0 (u - f) := by
    apply GeneralDim.componentL2Subpolynomial_zero_of_slopeAsymptotics
    intro ε hε
    obtain ⟨R₀, hR₀, hR⟩ := hqu.2 ε hε
    refine ⟨R₀, hR₀, fun R hR₀R x hx => ?_⟩
    simpa only [Pi.sub_apply, componentSlope, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, f]
      using hR R hR₀R x hx
  have hv₀ : componentL2Subpolynomial C 0 (v - f) := by
    unfold componentL2Subpolynomial
    let B := K * ∑ i, |q i|
    have hT : Tendsto (fun r : ℝ => B * r ^ (-δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul B
    refine squeeze_zero' ?_ ?_ hT
    · exact (eventually_ge_atTop (1 : ℝ)).mono fun r hr =>
        mul_nonneg (inv_nonneg.2 (by positivity)) (componentBallL2_nonneg C 0 r _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Y ω)] with r hr hrY
      have hr₀ := zero_lt_one.trans_le hr
      calc
        _ ≤ (r ^ (0 + 1 : ℕ))⁻¹ * (B * r ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_left (hvr r hrY) (by positivity)
        _ = _ := by
          rw [zero_add, pow_one, sub_eq_add_neg, Real.rpow_add hr₀, Real.rpow_one]
          field_simp
  have hv₀' : componentL2Subpolynomial C 0 (-(v - f)) := by
    simpa only [neg_one_smul] using componentL2Subpolynomial_smul C 0 hv₀ (-1)
  have hw₀ := componentL2Subpolynomial_add C 0 hu₀ hv₀'
  rw [show (u - f) + -(v - f) = u - v by abel] at hw₀
  have hmem : u - v ∈ harmonicGrowthSpace C 0 := by
    refine ⟨fun x => ?_, hw₀⟩
    rw [componentLaplacian_sub, hu.1 x, hv.1 x, sub_zero]
  obtain ⟨-, hL'⟩ := hL
  obtain ⟨hfin₀, hrank₀, -⟩ := hL' h
  obtain ⟨a, ha⟩ := harmonicGrowthSpace_zero_eq_const C hfin₀ hrank₀ (u - v) hmem
  let q' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 q
  refine ⟨a, q', fun r hr => ?_⟩
  have hr₁ : 1 ≤ r := (le_max_right (Y ω) 1).trans ((hX₀ ω).trans hr)
  have hr₀ := zero_lt_one.trans_le hr₁
  have hrY : Y ω ≤ r := (le_max_left (Y ω) 1).trans ((hX₀ ω).trans hr)
  have hcoef : (∑ i, |q i|) ≤ (d : ℝ) * ‖q'‖ := by
    calc
      _ ≤ ∑ _i : Fin d, ‖q'‖ := sum_le_sum fun i _ => PiLp.norm_apply_le q' i
      _ = _ := by simp
  have he : (fun x : C => u x -
      (continuumAffineFun a q' : EuclideanSpace ℝ (Fin d) → ℝ) (latticeEuclideanEmbedding x.val)) =
      fun x : C => v x - f x := by
    funext x
    have hx := congrFun ha x
    simp only [Pi.sub_apply] at hx
    have hslope : inner ℝ q' (latticeEuclideanEmbedding x.val) = f x := by
      simp [f, componentSlope, q', latticeEuclideanEmbedding, PiLp.inner_apply, mul_comm]
    rw [continuumAffineFun_apply, hslope]
    linarith only [hx]
  have hlow := le_ballExcess_continuumAffine (0 : EuclideanSpace ℝ (Fin d)) hr₀
    (fun x => continuumAffineFun_apply a q' x)
  have hN := ballExcess_le_self (continuumBallSeminorm (0 : EuclideanSpace ℝ (Fin d)))
    (continuumConstants d) r (continuumAffineFun a q')
  have hsize : ‖q'‖ * r ≤ 4 * (2 : ℝ) ^ d *
      continuumBallSeminorm (0 : EuclideanSpace ℝ (Fin d)) r (continuumAffineFun a q') := by
    have heq : ‖q'‖ * r / 4 * (1 / 2 : ℝ) ^ d = ‖q'‖ * r / (4 * (2 : ℝ) ^ d) := by
      rw [div_pow, one_pow]
      ring
    have h₁ := hlow.trans hN
    rw [heq, div_le_iff₀ (by positivity)] at h₁
    simpa only [mul_comm] using h₁
  rw [he]
  let A := continuumBallSeminorm (0 : EuclideanSpace ℝ (Fin d)) r (continuumAffineFun a q')
  have hA : 0 ≤ A := apply_nonneg _ _
  calc
    _ ≤ K * (∑ i, |q i|) * r ^ (1 - δ) := hvr r hrY
    _ ≤ K * ((d : ℝ) * ‖q'‖) * r ^ (1 - δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hK) (by positivity)
    _ = K * d * r ^ (-δ) * (‖q'‖ * r) := by
      rw [sub_eq_add_neg, Real.rpow_add hr₀, Real.rpow_one]
      ring
    _ ≤ K * d * r ^ (-δ) * (4 * 2 ^ d * A) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ ≤ K' * r ^ (-δ) * A := by
      have hcoef' : 4 * (2 : ℝ) ^ d * d * K ≤ K' := le_add_of_nonneg_right zero_le_one
      calc
        _ = (4 * (2 : ℝ) ^ d * d * K) * r ^ (-δ) * A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef'
          (Real.rpow_nonneg hr₀.le _)) hA


end Rigidity.Proofs.Regularity
