import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicDegreeTwo
import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville

/-!
# Mesoscopic degree-one regularity on the infinite cluster

The affine excess uses the volume normalization on balls of the infinite cluster.
-/

namespace Rigidity.Proofs.Regularity

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ} {ω : Configuration d}

/-- Every affine function is a harmonic quadratic function with zero quadratic part. -/
theorem clusterAffine_le_clusterHarmonicQuadratic (C : OpenComponent ω) :
    clusterAffine C ≤ clusterHarmonicQuadratic C := by
  rintro f ⟨a, p, ha⟩
  exact ⟨a, p, 0, by simp, fun x => by simp [ha, quadForm]⟩

/-- Harmonic quadratic functions are quadratic functions. -/
theorem clusterHarmonicQuadratic_le_clusterQuadratic (C : OpenComponent ω) :
    clusterHarmonicQuadratic C ≤ clusterQuadratic C := by
  rintro f ⟨a, p, M, _, hf⟩
  exact ⟨a, p, M, hf⟩

/-- Density in cubes gives the quadratic comparison on harmonic quadratics. -/
theorem polynomialComparison_clusterHarmonicQuadratic (C : OpenComponent ω) (z : Vertex d)
    {ℓ κ : ℝ} (R : ℝ) (hd : 0 < d) (hκ : 0 < κ)
    (hcube : ClusterCubeDensity C z (quadLocality d (capFraction d κ)) ℓ κ) :
    PolynomialComparison (componentBallSeminorm C z) (clusterAffine C)
      (clusterHarmonicQuadratic C) 2 (quadLocality d (capFraction d κ) * max ℓ 1) R
      (d / quadLowerConst d κ (capFraction d κ)) :=
  (polynomialComparison_clusterQuadratic C z R hd hκ hcube).of_le_high _
    (clusterHarmonicQuadratic_le_clusterQuadratic C)

/-- The two normalizations differ by the square root of the volume fraction. -/
theorem iInf_clusterBallVolumeL2_eq (C : OpenComponent ω) (P : AddSubgroup (C → ℝ))
    {r : ℝ} (hr : 0 ≤ r) (u : C → ℝ) :
    (⨅ w : P, clusterBallVolumeL2 C r (u - w)) =
      Real.sqrt (((componentEuclideanBall C 0 r).card : ℝ) / r ^ d) *
        ballExcess (componentBallSeminorm C 0) P r u := by
  rw [ballExcess, Real.mul_iInf_of_nonneg (Real.sqrt_nonneg _)]
  exact iInf_congr fun w => by
    rw [clusterBallVolumeL2_eq C hr, componentBallSeminorm_apply]

/-- Cube density bounds the number of cluster vertices in each sufficiently large ball. -/
theorem clusterBall_card_lower_of_cubeDensity (C : OpenComponent ω) (z : Vertex d)
    {ℓ κ r : ℝ} (hd : 0 < d) (hκ : 0 < κ)
    (hcube : ClusterCubeDensity C z (24 * Real.sqrt d) ℓ κ)
    (hr : 6 * Real.sqrt d * max ℓ 1 ≤ r) :
    κ * (r / (6 * Real.sqrt d)) ^ d ≤ (componentEuclideanBall C z r).card := by
  classical
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hmax1 : 1 ≤ max ℓ 1 := le_max_right _ _
  have hr6 : 6 * Real.sqrt d ≤ r := by nlinarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr6
  have hrℓ : 6 * Real.sqrt d * ℓ ≤ r :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hr
  have hx : 1 ≤ r / (2 * Real.sqrt d) := by rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 3)
  have h3m : r / (6 * Real.sqrt d) < 3 ^ m := by
    rw [pow_succ] at hm2
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hm2
    linarith
  have hℓ : ℓ ≤ 3 ^ m := by
    refine le_trans ?_ h3m.le
    rw [le_div_iff₀ (by positivity)]; linarith
  have hw : dist (latticeEuclideanEmbedding z) (latticeEuclideanEmbedding z) +
      Real.sqrt d * 3 ^ m < r := by
    rw [dist_self, zero_add]
    rw [le_div_iff₀ (by positivity)] at hm1
    linarith
  have hr24 : r ≤ 24 * Real.sqrt d * 3 ^ m := by
    rw [pow_succ, div_lt_iff₀ (by positivity)] at hm2
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) m]
  have hcount := le_card_filter_of_clusterCubeDensity C z hcube hℓ hw hr24
    (fun _ => True) fun _ _ => trivial
  rw [Finset.filter_true] at hcount
  have hpow : (r / (6 * Real.sqrt d)) ^ d ≤ (3 ^ m) ^ d :=
    pow_le_pow_left₀ (div_nonneg hr0.le (by positivity)) h3m.le d
  have h3 : (3 : ℝ) ^ (d * m) = (3 ^ m) ^ d := by rw [show d * m = m * d from mul_comm d m, pow_mul]
  rw [h3] at hcount
  exact (mul_le_mul_of_nonneg_left hpow hκ.le).trans hcount

/-- Volume fractions at two large radii are comparable in the reverse direction as well. -/
theorem clusterBall_volumeFraction_le_of_cubeDensity (C : OpenComponent ω) (z : Vertex d)
    {ℓ κ r R : ℝ} (hd : 0 < d) (hκ : 0 < κ)
    (hcube : ClusterCubeDensity C z (24 * Real.sqrt d) ℓ κ)
    (hr : 1 ≤ r) (hR : 6 * Real.sqrt d * max ℓ 1 ≤ R) :
    Real.sqrt (((componentEuclideanBall C z r).card : ℝ) / r ^ d) ≤
      Real.sqrt ((5 * (6 * Real.sqrt d)) ^ d / κ) *
        Real.sqrt (((componentEuclideanBall C z R).card : ℝ) / R ^ d) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hmax1 : 1 ≤ max ℓ 1 := le_max_right _ _
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hr0 : 0 < r := by linarith
  have hup : ((componentEuclideanBall C z r).card : ℝ) ≤ (5 * r) ^ d :=
    (card_componentEuclideanBall_le C z hr0.le).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) d)
  have hlow := clusterBall_card_lower_of_cubeDensity C z hd hκ hcube hR
  have hup' : ((componentEuclideanBall C z r).card : ℝ) / r ^ d ≤ (5 : ℝ) ^ d := by
    rw [div_le_iff₀ (pow_pos hr0 d), ← mul_pow]
    exact hup
  have hlow' : κ / (6 * Real.sqrt d) ^ d ≤
      ((componentEuclideanBall C z R).card : ℝ) / R ^ d := by
    rw [le_div_iff₀ (pow_pos hR0 d)]
    rw [div_pow] at hlow
    rw [div_mul_eq_mul_div]
    simpa only [mul_div_assoc] using hlow
  have hfrac : ((componentEuclideanBall C z r).card : ℝ) / r ^ d ≤
      ((5 * (6 * Real.sqrt d)) ^ d / κ) *
        (((componentEuclideanBall C z R).card : ℝ) / R ^ d) := by
    calc ((componentEuclideanBall C z r).card : ℝ) / r ^ d ≤ (5 : ℝ) ^ d := hup'
      _ = ((5 * (6 * Real.sqrt d)) ^ d / κ) * (κ / (6 * Real.sqrt d) ^ d) := by
        rw [mul_pow]
        field_simp
      _ ≤ ((5 * (6 * Real.sqrt d)) ^ d / κ) *
          (((componentEuclideanBall C z R).card : ℝ) / R ^ d) :=
        mul_le_mul_of_nonneg_left hlow' (by positivity)
  calc Real.sqrt (((componentEuclideanBall C z r).card : ℝ) / r ^ d) ≤
      Real.sqrt (((5 * (6 * Real.sqrt d)) ^ d / κ) *
        (((componentEuclideanBall C z R).card : ℝ) / R ^ d)) := Real.sqrt_le_sqrt hfrac
    _ = _ := Real.sqrt_mul (by positivity) _

/-- Transfer a normalized affine excess estimate back to volume normalization. -/
theorem clusterBallVolumeL2_excess_le_of_ballExcess (C : OpenComponent ω)
    {r R A B δ L : ℝ} (hr : 0 < r) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvol : Real.sqrt (((componentEuclideanBall C 0 r).card : ℝ) / r ^ d) ≤
      L * Real.sqrt (((componentEuclideanBall C 0 R).card : ℝ) / R ^ d))
    (u : C → ℝ)
    (h : ballExcess (componentBallSeminorm C 0) (clusterAffine C) r u ≤
      A * (r / R) ^ 2 * ballExcess (componentBallSeminorm C 0) (clusterAffine C) R u +
        B * r ^ (-δ) * (r / R) * componentBallSeminorm C 0 R u) :
    (⨅ w : clusterAffine C, clusterBallVolumeL2 C r (u - w)) ≤
      L * A * (r / R) ^ 2 * (⨅ w : clusterAffine C, clusterBallVolumeL2 C R (u - w)) +
        L * B * r ^ (-δ) * (r / R) * clusterBallVolumeL2 C R u := by
  rw [iInf_clusterBallVolumeL2_eq C (clusterAffine C) hr.le,
    iInf_clusterBallVolumeL2_eq C (clusterAffine C) hR.le, clusterBallVolumeL2_eq C hR.le,
    ← componentBallSeminorm_apply]
  have hq : 0 ≤ A * (r / R) ^ 2 *
        ballExcess (componentBallSeminorm C 0) (clusterAffine C) R u +
      B * r ^ (-δ) * (r / R) * componentBallSeminorm C 0 R u := by
    have hD := ballExcess_nonneg (componentBallSeminorm C 0) (clusterAffine C) R u
    have hN := apply_nonneg (componentBallSeminorm C 0 R) u
    positivity
  have h1 := mul_le_mul_of_nonneg_left h
    (Real.sqrt_nonneg (((componentEuclideanBall C 0 r).card : ℝ) / r ^ d))
  have h2 := mul_le_mul_of_nonneg_right hvol hq
  nlinarith

/-- The sum of radii along a geometric sequence. -/
theorem sum_geometric_radii_le {θ ρ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hρ : 0 ≤ ρ) (n : ℕ) :
    ∑ i ∈ range (n + 1), θ ^ i * ρ ≤ ρ / (1 - θ) := by
  have hs : ∑ i ∈ range (n + 1), θ ^ i ≤ 1 / (1 - θ) := by
    calc ∑ i ∈ range (n + 1), θ ^ i ≤ θ ^ 0 / (1 - θ) := by
          rw [range_eq_Ico]
          exact geom_sum_Ico_le_of_lt_one hθ0 hθ1
      _ = 1 / (1 - θ) := by rw [pow_zero]
  rw [← sum_mul]
  calc (∑ i ∈ range (n + 1), θ ^ i) * ρ ≤ (1 / (1 - θ)) * ρ :=
        mul_le_mul_of_nonneg_right hs hρ
    _ = ρ / (1 - θ) := by ring

/-- Negative powers of geometric radii sum in terms of the smallest radius. -/
theorem sum_geometric_radii_neg_rpow_le {θ ρ β : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hρ : 0 < ρ) (hβ : 0 < β) (n : ℕ) :
    ∑ i ∈ range (n + 1), (θ ^ i * ρ) ^ (-β) ≤
      (θ ^ n * ρ) ^ (-β) * (1 + 1 / (1 - θ ^ β)) := by
  have hq0 : 0 ≤ θ ^ β := Real.rpow_nonneg hθ0.le _
  have hq1 : θ ^ β < 1 := Real.rpow_lt_one hθ0.le hθ1 hβ
  have hrw : ∀ i ∈ range n, (θ ^ i * ρ) ^ (-β) =
      (θ ^ n * ρ) ^ (-β) * (θ ^ β) ^ (n - i) := fun i hi => by
    rw [rpow_neg_geometric hθ0 hρ (mem_range.1 hi).le, mul_comm]
  have hs : ∑ i ∈ range n, (θ ^ i * ρ) ^ (-β) ≤
      (θ ^ n * ρ) ^ (-β) * (1 / (1 - θ ^ β)) := by
    rw [sum_congr rfl hrw, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_range_pow_sub_le hq0 hq1 n)
      (Real.rpow_nonneg (by positivity) _)
  rw [sum_range_succ]
  nlinarith

/-- Summation of a cubic excess term and a negative-power correction after division by radius squared. -/
theorem sum_geometric_excess_le {θ ρ β A B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hρ : 0 < ρ) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {T : ℕ → ℝ} {n : ℕ}
    (hT : ∀ i ∈ range (n + 1), T i ≤ A * (θ ^ i * ρ) + B * (θ ^ i * ρ) ^ (-β)) :
    ∑ i ∈ range (n + 1), T i ≤
      A * (ρ / (1 - θ)) +
        B * ((θ ^ n * ρ) ^ (-β) * (1 + 1 / (1 - θ ^ β))) := by
  calc
    ∑ i ∈ range (n + 1), T i ≤
        ∑ i ∈ range (n + 1), (A * (θ ^ i * ρ) + B * (θ ^ i * ρ) ^ (-β)) :=
      sum_le_sum hT
    _ = A * (∑ i ∈ range (n + 1), θ ^ i * ρ) +
          B * (∑ i ∈ range (n + 1), (θ ^ i * ρ) ^ (-β)) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ A * (ρ / (1 - θ)) +
          B * ((θ ^ n * ρ) ^ (-β) * (1 + 1 / (1 - θ ^ β))) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_geometric_radii_le hθ0.le hθ1 hρ.le n) hA)
        (mul_le_mul_of_nonneg_left (sum_geometric_radii_neg_rpow_le hθ0 hθ1 hρ hβ n) hB)

/-- Restoring the quadratic normalization to the error term. -/
theorem sq_mul_rpow_neg_add_one {r δ : ℝ} (hr : 0 < r) :
    r ^ 2 * r ^ (-(δ + 1)) = r ^ (-δ) * r := by
  have h : -(δ + 1) = -δ - 1 := by ring
  rw [h, Real.rpow_sub hr, Real.rpow_one]
  field_simp

/-- Normalize a cubic excess bound by the square of the smaller radius. -/
theorem div_sq_le_of_cubic_excess {D C E V δ r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : D ≤ C * (r / R) ^ 3 * E + C * r ^ (-δ) * (r / R) * V) :
    D / r ^ 2 ≤ (C * E / R ^ 3) * r + (C * V / R) * r ^ (-(δ + 1)) := by
  have he : r ^ (-(δ + 1)) = r ^ (-δ) / r := by
    have : -(δ + 1) = -δ - 1 := by ring
    rw [this, Real.rpow_sub hr, Real.rpow_one]
  have hdiv := div_le_div_of_nonneg_right h (sq_nonneg r)
  calc
    D / r ^ 2 ≤ (C * (r / R) ^ 3 * E + C * r ^ (-δ) * (r / R) * V) / r ^ 2 := hdiv
    _ = (C * E / R ^ 3) * r + (C * V / R) * r ^ (-(δ + 1)) := by
      rw [he]
      field_simp

/-- Every positive radius below `R` is a dyadic descendant of a radius in `(R/2, R]`. -/
theorem exists_dyadic_top {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) :
    ∃ (n : ℕ) (ρ : ℝ), r = (1 / 2 : ℝ) ^ n * ρ ∧ R / 2 < ρ ∧ ρ ≤ R := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR)
    ((div_le_one hR).2 hrR) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hp : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  refine ⟨n, r / (1 / 2 : ℝ) ^ n, ?_, ?_, ?_⟩
  · field_simp
  · rw [lt_div_iff₀ hp]
    rw [lt_div_iff₀ hR, pow_succ] at hn1
    nlinarith
  · rw [div_le_iff₀ hp]
    rw [div_le_iff₀ hR] at hn2
    nlinarith

/-- A bound at the top radius can be put in cubic-decay form when `R/2 ≤ ρ`. -/
theorem div_sq_le_of_top_radius {D K E ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (htop : R / 2 ≤ ρ) (hD : D ≤ K * E) :
    D / ρ ^ 2 ≤ (8 * K * E / R ^ 3) * ρ := by
  have hp : R ^ 3 ≤ 8 * ρ ^ 3 := by
    have h := pow_le_pow_left₀ hR.le (show R ≤ 2 * ρ by linarith) 3
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hK hE)
  have hdiv : K * E / ρ ^ 2 ≤ (8 * K * E / R ^ 3) * ρ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (div_le_div_of_nonneg_right hD (sq_nonneg ρ)).trans hdiv

/-- Radius monotonicity controls the top quadratic excess by the affine excess at `R`. -/
theorem ballExcess_top_div_sq_le {F : Type*} [AddCommGroup F]
    (N : ℝ → AddGroupSeminorm F) {P Q : AddSubgroup F} (hPQ : P ≤ Q)
    {X R CV γ ρ : ℝ} (hCV : 0 ≤ CV) (hγ : 0 ≤ γ) (hR : 0 < R) (hρ : 0 < ρ)
    (hXρ : X ≤ ρ) (hρR : ρ ≤ R) (hhalf : R / 2 ≤ ρ)
    (hmono : RadiusMonotone N X R CV γ) (u : F) :
    ballExcess N Q ρ u / ρ ^ 2 ≤
      (8 * (CV * (2 : ℝ) ^ γ) * ballExcess N P R u / R ^ 3) * ρ := by
  have hE := ballExcess_nonneg N P R u
  have hratio : R / ρ ≤ 2 := by rw [div_le_iff₀ hρ]; linarith
  have hpow : (R / ρ) ^ γ ≤ (2 : ℝ) ^ γ :=
    Real.rpow_le_rpow (div_nonneg hR.le hρ.le) hratio hγ
  have hQ := ballExcess_anti N hPQ ρ u
  have hP := ballExcess_le_of_radiusMonotone N P hCV hmono hXρ hρR le_rfl hρ u
  have hbig : ballExcess N Q ρ u ≤ (CV * (2 : ℝ) ^ γ) * ballExcess N P R u := by
    refine hQ.trans (hP.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCV) hE
  exact div_sq_le_of_top_radius hρ hR (by positivity) hE hhalf hbig

/-- Descending a quadratic excess to an affine excess along geometric radii. -/
theorem ballExcess_le_of_geometric_quadratic {F : Type*} [AddCommGroup F]
    (N : ℝ → AddGroupSeminorm F) {P Q : AddSubgroup F} (hPQ : P ≤ Q)
    {X R CV CP γ θ ρ β A B : ℝ} (hX : 0 < X) (hCV : 0 ≤ CV) (hCP : 0 ≤ CP)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hρ : 0 < ρ) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmono : RadiusMonotone N X R CV γ) (hpc : PolynomialComparison N P Q 2 X R CP)
    {n : ℕ} (hρR : ρ ≤ R) (hXn : X ≤ θ ^ n * ρ) (u : F)
    (hT : ∀ i ∈ range (n + 1),
      ballExcess N Q (θ ^ i * ρ) u / (θ ^ i * ρ) ^ 2 ≤
        A * (θ ^ i * ρ) + B * (θ ^ i * ρ) ^ (-β)) :
    ballExcess N P (θ ^ n * ρ) u ≤
      (θ ^ n * ρ) ^ 2 * ((1 + CP + CP * CV * θ⁻¹ ^ γ / θ ^ 2) *
        (A * (ρ / (1 - θ)) +
          B * ((θ ^ n * ρ) ^ (-β) * (1 + 1 / (1 - θ ^ β))))) +
      2 * CP * (θ ^ n) ^ 2 * ballExcess N P ρ u := by
  have htel := ballExcess_le_sum_geometric N hPQ hX hCV hCP hθ0 hθ1.le hmono hpc hρR hXn u
  have hsum := sum_geometric_excess_le hθ0 hθ1 hρ hβ hA hB hT
  have hL : 0 ≤ 1 + CP + CP * CV * θ⁻¹ ^ γ / θ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hL)
    (sq_nonneg (θ ^ n * ρ))
  linarith

/-- Cubic decay on the smaller radii and a bound at the top radius give the telescoping estimate. -/
theorem ballExcess_le_of_geometric_cubic {F : Type*} [AddCommGroup F]
    (N : ℝ → AddGroupSeminorm F) {P Q : AddSubgroup F} (hPQ : P ≤ Q)
    {X R CV CP γ θ ρ δ C E V A₀ : ℝ} (hX : 0 < X) (hR : 0 < R)
    (hCV : 0 ≤ CV) (hCP : 0 ≤ CP) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hC : 0 ≤ C) (hE : 0 ≤ E) (hV : 0 ≤ V) (hA₀ : 0 ≤ A₀)
    (hmono : RadiusMonotone N X R CV γ) (hpc : PolynomialComparison N P Q 2 X R CP)
    {n : ℕ} (hρR : ρ ≤ R) (hXn : X ≤ θ ^ n * ρ) (u : F)
    (htop : ballExcess N Q ρ u / ρ ^ 2 ≤ A₀ * ρ)
    (hsmall : ∀ i ∈ range (n + 1), i ≠ 0 →
      ballExcess N Q (θ ^ i * ρ) u ≤
        C * ((θ ^ i * ρ) / R) ^ 3 * E +
          C * (θ ^ i * ρ) ^ (-δ) * ((θ ^ i * ρ) / R) * V) :
    ballExcess N P (θ ^ n * ρ) u ≤
      (θ ^ n * ρ) ^ 2 * ((1 + CP + CP * CV * θ⁻¹ ^ γ / θ ^ 2) *
        ((A₀ + C * E / R ^ 3) * (ρ / (1 - θ)) +
          (C * V / R) * ((θ ^ n * ρ) ^ (-(δ + 1)) *
            (1 + 1 / (1 - θ ^ (δ + 1)))))) +
      2 * CP * (θ ^ n) ^ 2 * ballExcess N P ρ u := by
  have hA : 0 ≤ A₀ + C * E / R ^ 3 := by positivity
  have hB : 0 ≤ C * V / R := by positivity
  have hT : ∀ i ∈ range (n + 1),
      ballExcess N Q (θ ^ i * ρ) u / (θ ^ i * ρ) ^ 2 ≤
        (A₀ + C * E / R ^ 3) * (θ ^ i * ρ) +
          (C * V / R) * (θ ^ i * ρ) ^ (-(δ + 1)) := by
    intro i hi
    have hri : 0 < θ ^ i * ρ := mul_pos (pow_pos hθ0 i) hρ
    by_cases hi0 : i = 0
    · subst i
      simp only [pow_zero, one_mul]
      have h1 : 0 ≤ C * E / R ^ 3 * ρ := by positivity
      have h2 : 0 ≤ (C * V / R) * ρ ^ (-(δ + 1)) := by positivity
      nlinarith
    · have h1 := div_sq_le_of_cubic_excess hri hR (hsmall i hi hi0)
      have h2 : 0 ≤ A₀ * (θ ^ i * ρ) := by positivity
      nlinarith
  exact ballExcess_le_of_geometric_quadratic N hPQ hX hCV hCP hθ0 hθ1 hρ
    (by linarith : 0 < δ + 1) hA hB hmono hpc hρR hXn u hT

/-- The geometric descent has quadratic decay and the original correction term. -/
theorem geometric_cubic_descent_algebra {r R ρ δ A E V K CP L G D Dρ t : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hρR : ρ ≤ R)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K) (hCP : 0 ≤ CP)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (htR : t ≤ 2 * (r / R))
    (hDρ : Dρ ≤ K * E)
    (hcore : D ≤ r ^ 2 * (L * ((8 * K * E / R ^ 3 + A * E / R ^ 3) * (2 * ρ) +
      (A * V / R) * (r ^ (-(δ + 1)) * G))) + 2 * CP * t ^ 2 * Dρ) :
    D ≤ (2 * L * (8 * K + A) + 8 * CP * K) * (r / R) ^ 2 * E +
      L * A * G * r ^ (-δ) * (r / R) * V := by
  have hfirst : r ^ 2 * (L * ((8 * K * E / R ^ 3 + A * E / R ^ 3) * (2 * ρ))) ≤
      2 * L * (8 * K + A) * (r / R) ^ 2 * E := by
    have hcoef : 0 ≤ r ^ 2 * L * (2 * (8 * K + A) * E / R ^ 3) := by positivity
    calc r ^ 2 * (L * ((8 * K * E / R ^ 3 + A * E / R ^ 3) * (2 * ρ))) =
        (r ^ 2 * L * (2 * (8 * K + A) * E / R ^ 3)) * ρ := by ring
      _ ≤ (r ^ 2 * L * (2 * (8 * K + A) * E / R ^ 3)) * R :=
        mul_le_mul_of_nonneg_left hρR hcoef
      _ = 2 * L * (8 * K + A) * (r / R) ^ 2 * E := by field_simp
  have hsecond : r ^ 2 * (L * ((A * V / R) * (r ^ (-(δ + 1)) * G))) =
      L * A * G * r ^ (-δ) * (r / R) * V := by
    calc r ^ 2 * (L * ((A * V / R) * (r ^ (-(δ + 1)) * G))) =
        (L * A * G * V / R) * (r ^ 2 * r ^ (-(δ + 1))) := by ring
      _ = L * A * G * r ^ (-δ) * (r / R) * V := by
        rw [sq_mul_rpow_neg_add_one hr]
        ring
  have ht2 : t ^ 2 ≤ (2 * (r / R)) ^ 2 := pow_le_pow_left₀ ht htR 2
  have hthird : 2 * CP * t ^ 2 * Dρ ≤ 8 * CP * K * (r / R) ^ 2 * E := by
    calc 2 * CP * t ^ 2 * Dρ ≤ 2 * CP * t ^ 2 * (K * E) :=
          mul_le_mul_of_nonneg_left hDρ (by positivity)
      _ ≤ 2 * CP * (2 * (r / R)) ^ 2 * (K * E) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by positivity)) (by positivity)
      _ = 8 * CP * K * (r / R) ^ 2 * E := by ring
  nlinarith

/-- Cubic decay of the higher excess implies quadratic decay of the lower excess. -/
theorem ballExcess_le_of_cubic_decay {F : Type*} [AddCommGroup F]
    (N : ℝ → AddGroupSeminorm F) {P Q : AddSubgroup F} (hPQ : P ≤ Q)
    {X R CV CP γ δ A : ℝ} (hX : 0 < X) (hCV : 0 ≤ CV) (hCP : 0 ≤ CP)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hmono : RadiusMonotone N X R CV γ) (hpc : PolynomialComparison N P Q 2 X R CP)
    (u : F) (hXR : 2 * X ≤ R)
    (hdec : ∀ t : ℝ, X ≤ t → t ≤ R / 2 →
      ballExcess N Q t u ≤ A * (t / R) ^ 3 * ballExcess N Q R u +
        A * t ^ (-δ) * (t / R) * N R u)
    {r : ℝ} (hXr : X ≤ r) (hrR : r ≤ R / 2) :
    let K := CV * (2 : ℝ) ^ γ
    let L := 1 + CP + CP * CV * (2 : ℝ) ^ γ / (1 / 2 : ℝ) ^ 2
    let G := 1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ + 1))
    ballExcess N P r u ≤
      (2 * L * (8 * K + A) + 8 * CP * K) * (r / R) ^ 2 * ballExcess N P R u +
        L * A * G * r ^ (-δ) * (r / R) * N R u := by
  dsimp only
  have hr : 0 < r := hX.trans_le hXr
  have hR : 0 < R := by linarith
  have hrR' : r ≤ R := by linarith
  obtain ⟨n, ρ, hrid, hρlo, hρR⟩ := exists_dyadic_top hr hR hrR'
  have hρ : 0 < ρ := by linarith
  have hpow1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrρ : r ≤ ρ := by
    rw [hrid]
    exact mul_le_of_le_one_left hρ.le hpow1
  have hXρ : X ≤ ρ := hXr.trans hrρ
  set K := CV * (2 : ℝ) ^ γ with hK
  set L := 1 + CP + CP * CV * (2 : ℝ) ^ γ / (1 / 2 : ℝ) ^ 2 with hL
  set G := 1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ + 1)) with hG
  set E := ballExcess N P R u with hEdef
  set V := N R u with hVdef
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hE : 0 ≤ E := ballExcess_nonneg N P R u
  have hV : 0 ≤ V := apply_nonneg (N R) u
  have htop := ballExcess_top_div_sq_le N hPQ hCV hγ hR hρ hXρ hρR hρlo.le hmono u
  have htop' : ballExcess N Q ρ u / ρ ^ 2 ≤ (8 * K * E / R ^ 3) * ρ := by
    simpa only [hK, hEdef] using htop
  have hsmall : ∀ i ∈ range (n + 1), i ≠ 0 →
      ballExcess N Q ((1 / 2 : ℝ) ^ i * ρ) u ≤
        A * (((1 / 2 : ℝ) ^ i * ρ) / R) ^ 3 * E +
          A * ((1 / 2 : ℝ) ^ i * ρ) ^ (-δ) * (((1 / 2 : ℝ) ^ i * ρ) / R) * V := by
    intro i hi hi0
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hi1 : 1 ≤ i := by omega
    have hpowin : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hin
    have hpowi : (1 / 2 : ℝ) ^ i ≤ 1 / 2 := by
      simpa using (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hi1)
    have hXi : X ≤ (1 / 2 : ℝ) ^ i * ρ := by
      rw [hrid] at hXr
      exact hXr.trans (mul_le_mul_of_nonneg_right hpowin hρ.le)
    have hiR : (1 / 2 : ℝ) ^ i * ρ ≤ R / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hpowi hρ.le
      nlinarith
    have hi0' : 0 < (1 / 2 : ℝ) ^ i * ρ := hX.trans_le hXi
    have hdec' := hdec _ hXi hiR
    have hanti := ballExcess_anti N hPQ R u
    have hcoeff : 0 ≤ A * (((1 / 2 : ℝ) ^ i * ρ) / R) ^ 3 := by positivity
    have hchange := mul_le_mul_of_nonneg_left hanti hcoeff
    linarith
  have hXn : X ≤ (1 / 2 : ℝ) ^ n * ρ := by rw [← hrid]; exact hXr
  have hgeo := ballExcess_le_of_geometric_cubic N hPQ hX hR hCV hCP
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hρ hδ hA hE hV (by positivity : 0 ≤ 8 * K * E / R ^ 3)
    hmono hpc hρR hXn u htop' hsmall
  have hcore : ballExcess N P r u ≤ r ^ 2 * (L *
      ((8 * K * E / R ^ 3 + A * E / R ^ 3) * (2 * ρ) +
        (A * V / R) * (r ^ (-(δ + 1)) * G))) +
      2 * CP * ((1 / 2 : ℝ) ^ n) ^ 2 * ballExcess N P ρ u := by
    rw [← hrid] at hgeo
    have he : ρ / (1 - (1 / 2 : ℝ)) = 2 * ρ := by ring
    have hi : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [he, hi] at hgeo
    simpa only [hL, hG] using hgeo
  have hratio : R / ρ ≤ 2 := by rw [div_le_iff₀ hρ]; linarith
  have hpow : (R / ρ) ^ γ ≤ (2 : ℝ) ^ γ :=
    Real.rpow_le_rpow (div_nonneg hR.le hρ.le) hratio hγ
  have hDρ : ballExcess N P ρ u ≤ K * E := by
    have hmono' := ballExcess_le_of_radiusMonotone N P hCV hmono hXρ hρR le_rfl hρ u
    rw [hK, hEdef]
    exact hmono'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCV) hE)
  have ht : (1 / 2 : ℝ) ^ n ≤ 2 * (r / R) := by
    have hinv : 1 / ρ ≤ 2 / R := by rw [div_le_div_iff₀ hρ hR]; linarith
    have hmul := mul_le_mul_of_nonneg_left hinv hr.le
    have he : (1 / 2 : ℝ) ^ n = r / ρ := by rw [hrid]; field_simp
    rw [he]
    calc r / ρ = r * (1 / ρ) := by ring
      _ ≤ r * (2 / R) := hmul
      _ = 2 * (r / R) := by ring
  have hres := geometric_cubic_descent_algebra hr hR hρR hA hE hK0 hCP hL0
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n) ht hDρ hcore
  simpa only [hK, hL, hG, hEdef, hVdef] using hres

/-- The degree-one mesoscopic excess estimate for a fixed bond-percolation law. -/
def MesoscopicDegreeOneAt (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∃ s C₀ δ : ℝ, 0 < s ∧ 0 < C₀ ∧ 0 < δ ∧
  ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s C₀ ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ R : ℝ, 2 * X ω ≤ R → ∀ u : uniqueInfiniteComponent h → ℝ,
      IsHarmonicInBall (uniqueInfiniteComponent h) R u →
      ∀ r : ℝ, X ω ≤ r → r ≤ R / 2 →
        (⨅ w : clusterAffine (uniqueInfiniteComponent h),
            clusterBallVolumeL2 (uniqueInfiniteComponent h) r (u - w)) ≤
          C * (r / R) ^ 2 * (⨅ w : clusterAffine (uniqueInfiniteComponent h),
              clusterBallVolumeL2 (uniqueInfiniteComponent h) R (u - w)) +
            C * r ^ (-δ) * (r / R) * clusterBallVolumeL2 (uniqueInfiniteComponent h) R u

/-- The degree-one mesoscopic estimate holds for every supercritical bond-percolation law. -/
theorem mesoscopicDegreeOneAt_holds [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : MesoscopicDegreeOneAt d p := by
  have hd0 : 0 < d := by omega
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd0)
  obtain ⟨s₁, C₁, δ, hs₁, hC₁, hδ, X₁, hX₁m, hX₁0, hX₁os, A₀, hae₁⟩ :=
    mesoscopicDegreeTwoAt_holds hd hpc hp1
  have hθp : 0 < theta d p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  set κ := theta d p / 2 with hκdef
  have hκ : 0 < κ := by rw [hκdef]; positivity
  set Λ := quadLocality d (capFraction d κ) with hΛdef
  have hΛ24 : 24 * Real.sqrt d ≤ Λ := le_quadLocality hd0 (capFraction_pos hd0 hκ)
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ24
  obtain ⟨s₂, C₂, hs₂, hC₂, hcube⟩ := exists_clusterCubeDensity_of_concentration hd p
    (cluster_density_concentration d hd p hpc hp1) Λ
  obtain ⟨M, hMm, hM0, hMos, hae₂⟩ := hcube 0
  set K := (5 * (6 * Real.sqrt d)) ^ d / κ with hKdef
  have hK : 0 < K := by rw [hKdef]; positivity
  set CV := Real.sqrt K with hCVdef
  have hCV : 0 < CV := by rw [hCVdef]; exact Real.sqrt_pos.2 hK
  set CP := d / quadLowerConst d κ (capFraction d κ) with hCPdef
  have hquad := quadLowerConst_pos hd0 hκ (capFraction_pos hd0 hκ)
  have hCP : 0 ≤ CP := by rw [hCPdef]; positivity
  set γ : ℝ := d / 2 with hγdef
  have hγ : 0 ≤ γ := by rw [hγdef]; positivity
  set A := CV * max A₀ 1 with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  set K' := CV * (2 : ℝ) ^ γ with hK'def
  set L := 1 + CP + CP * CV * (2 : ℝ) ^ γ / (1 / 2 : ℝ) ^ 2 with hLdef
  set G := 1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ + 1)) with hGdef
  have hq : (1 / 2 : ℝ) ^ (δ + 1) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith only [hδ])
  have hqpos : 0 < 1 - (1 / 2 : ℝ) ^ (δ + 1) := by linarith only [hq]
  have hK' : 0 ≤ K' := by rw [hK'def]; positivity
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  have hG : 0 ≤ G := by rw [hGdef]; positivity
  set D₁ := 2 * L * (8 * K' + A) + 8 * CP * K' with hD₁def
  set D₂ := L * A * G with hD₂def
  have hD₁ : 0 ≤ D₁ := by rw [hD₁def]; positivity
  have hD₂ : 0 ≤ D₂ := by rw [hD₂def]; positivity
  set c := Λ + 1 with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hc1 : 1 ≤ c := by rw [hcdef]; linarith only [hΛ]
  set s := min s₁ s₂ with hsdef
  have hs : 0 < s := by rw [hsdef]; exact lt_min hs₁ hs₂
  have h1os := IsOsBond.mono_exponent hs (by rw [hsdef]; exact min_le_left _ _) hX₁m hX₁os
  have h2os := IsOsBond.mono_exponent hs (by rw [hsdef]; exact min_le_right _ _) hMm hMos
  have h3os := isOsBond_const (d := d) (p := p) one_pos hs
  have h23os := IsOsBond.max hs (by positivity) (by positivity) hMm measurable_const h2os h3os
  have h123os := IsOsBond.max hs (by positivity) (by positivity) hX₁m
    (hMm.max measurable_const) h1os h23os
  have hXos := IsOsBond.const_mul hc h123os
  set X : Configuration d → ℝ := fun ω => c * max (X₁ ω) (max (M ω) 1) with hXdef
  refine ⟨s, _, δ, hs, by positivity, hδ, X,
    (hX₁m.max (hMm.max measurable_const)).const_mul c, ?_, hXos,
    CV * (D₁ + D₂ + 1), by positivity, ?_⟩
  · intro ω
    have hm : 1 ≤ max (X₁ ω) (max (M ω) 1) := (le_max_right _ _).trans (le_max_right _ _)
    rw [hXdef]
    exact hm.trans (le_mul_of_one_le_left (by linarith only [hm]) hc1)
  filter_upwards [hae₁, hae₂] with ω h₁ h₂
  intro h R hR u hu r hr hrR
  let Cl : OpenComponent ω := uniqueInfiniteComponent h
  set m := max (X₁ ω) (max (M ω) 1) with hmdef
  have hm1 : 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hmX : X₁ ω ≤ m := le_max_left _ _
  have hmM : max (M ω) 1 ≤ m := le_max_right _ _
  have hXm : X ω = c * m := rfl
  have hmX' : m ≤ X ω := by rw [hXm]; exact le_mul_of_one_le_left (by linarith only [hm1]) hc1
  have hXX : X₁ ω ≤ X ω := hmX.trans hmX'
  have hX1 : 1 ≤ X ω := hm1.trans hmX'
  have hXΛ : Λ * max (M ω) 1 ≤ X ω := by
    rw [hXm]
    exact (mul_le_mul_of_nonneg_left hmM hΛ.le).trans
      (mul_le_mul_of_nonneg_right (by rw [hcdef]; linarith only []) (by linarith only [hm1]))
  have hX0 : 0 < X ω := by linarith only [hX1]
  have hr0 : 0 < r := hX0.trans_le hr
  have hR0 : 0 < R := by linarith only [hR, hX0]
  have hcubeω := h₂ h
  have hcube24 := hcubeω.of_le Cl 0 hΛ24
  have h24 : 24 * Real.sqrt d * max (M ω) 1 ≤ X ω :=
    (mul_le_mul_of_nonneg_right hΛ24 (by positivity)).trans hXΛ
  have h6 : 6 * Real.sqrt d * max (M ω) 1 ≤ X ω := by
    have hnonneg : 0 ≤ Real.sqrt d * max (M ω) 1 := by positivity
    nlinarith only [h24, hnonneg]
  have hvol := (clusterBallVolumeComparison_of_clusterCubeDensity Cl 0 R hd0 hκ hcube24).of_le h6
  have hcap := (clusterBallCapDensity_of_clusterCubeDensity Cl 0 R hd0 hκ hcube24).of_le h24
  have hmono := radiusMonotone_componentBallSeminorm Cl 0 hX0 hK.le hvol
  have hpc' := (polynomialComparison_clusterHarmonicQuadratic Cl 0 R hd0 hκ hcubeω).of_le _ hXΛ
  have hdec : ∀ t : ℝ, X ω ≤ t → t ≤ R / 2 →
      ballExcess (componentBallSeminorm Cl 0) (clusterHarmonicQuadratic Cl) t u ≤
        A * (t / R) ^ 3 * ballExcess (componentBallSeminorm Cl 0) (clusterHarmonicQuadratic Cl) R u +
          A * t ^ (-δ) * (t / R) * componentBallSeminorm Cl 0 R u := by
    intro t ht htR
    have ht0 : 0 < t := hX0.trans_le ht
    have htR' : t ≤ R := by linarith only [htR, hR0]
    have h7 := h₁ h R (by linarith only [hR, hXX]) u hu t (hXX.trans ht) htR
    have hcard := (hcap t ht htR').1
    have hh := ballExcess_le_of_clusterBallVolumeL2 Cl hK.le hvol ht htR' le_rfl ht0 hcard h7
    simpa only [hAdef, hCVdef, hKdef] using hh
  have hdesc := ballExcess_le_of_cubic_decay (componentBallSeminorm Cl 0)
    (clusterAffine_le_clusterHarmonicQuadratic Cl) hX0 hCV.le hCP hγ hδ hA hmono hpc' u hR hdec hr hrR
  have hfrac := clusterBall_volumeFraction_le_of_cubeDensity Cl 0 (r := r) (R := R)
    hd0 hκ hcube24 (by linarith only [hX1, hr]) (by linarith only [h6, hR, hX0])
  have htransfer := clusterBallVolumeL2_excess_le_of_ballExcess Cl hr0 hR0 hD₁ hD₂
    (by simpa only [hCVdef, hKdef] using hfrac) u (by
      simpa only [hD₁def, hD₂def, hK'def, hLdef, hGdef, hγdef] using hdesc)
  rw [← hKdef, ← hCVdef] at htransfer
  have hD₁' : CV * D₁ ≤ CV * (D₁ + D₂ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD₂]) hCV.le
  have hD₂' : CV * D₂ ≤ CV * (D₁ + D₂ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD₁]) hCV.le
  have hE : 0 ≤ (⨅ w : clusterAffine Cl, clusterBallVolumeL2 Cl R (u - w)) :=
    le_ciInf fun _ => Real.sqrt_nonneg _
  have hV : 0 ≤ clusterBallVolumeL2 Cl R u := Real.sqrt_nonneg _
  have hRr : 0 ≤ r / R := div_nonneg hr0.le hR0.le
  have hpow : 0 ≤ r ^ (-δ) := Real.rpow_nonneg hr0.le _
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁' (sq_nonneg (r / R))) hE
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD₂' hpow) hRr) hV
  linarith only [htransfer, h1, h2]

end Rigidity.Proofs.Regularity
