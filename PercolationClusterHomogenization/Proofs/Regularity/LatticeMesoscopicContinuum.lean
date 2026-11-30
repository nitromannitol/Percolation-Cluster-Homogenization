import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonVolumeDecay
import PercolationClusterHomogenization.Proofs.Regularity.FullyOpenLatticeTransfer
import PercolationClusterHomogenization.Proofs.Regularity.ExcessDecayComparison
import PercolationClusterHomogenization.Proofs.Regularity.ContinuumBallExcess

/-!
# Mesoscopic decay over continuum polynomials on the fully open lattice
-/

namespace Rigidity.Proofs.Regularity

open MvPolynomial LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

private theorem iInf_clusterConstants_volumeExcess {ω : Configuration d}
    (C : OpenComponent ω) (r : ℝ) (u : C → ℝ) :
    (⨅ w : clusterConstants C, clusterBallVolumeL2 C r (u - w)) =
      ⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a) := by
  apply le_antisymm
  · apply le_ciInf
    intro a
    exact iInf_le_of_le (fun _ => Real.sqrt_nonneg _)
      (⟨fun _ => a, ⟨a, fun _ => rfl⟩⟩ : clusterConstants C)
  · apply le_ciInf
    intro w
    obtain ⟨a, ha⟩ := w.property
    rw [show (w : C → ℝ) = fun _ => a from funext ha]
    exact iInf_le_of_le (fun _ => Real.sqrt_nonneg _) a

/-- With the lattice harmonicity margin, the fully open configuration has continuum-polynomial
excess decay with the inverse-radius error. Polynomial-dependent thresholds can be absorbed in
the constants while keeping the initial radius. -/
theorem exists_mesoscopicLatticeContinuumPolynomialDecay [NeZero d] (k : ℕ)
    {X κ₀ : ℝ} (hX : 1 ≤ X) (hκ₀ : 0 < κ₀)
    (hCard : ∀ r : ℝ, X ≤ r → κ₀ * r ^ d ≤ (componentEuclideanBall (latticeComponent d) 0 r).card)
    (hCube : ∀ (m : ℕ) (j : Vertex d), X ≤ (3 : ℝ) ^ m →
      (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
        (latticeEuclideanEmbedding (0 : Vertex d)) < ((3 : ℝ) ^ m) ^ 2) →
        (3 : ℝ) ^ (d * m) ≤
          (clusterCubePoints (latticeComponent d) 0 (((3 : ℝ) ^ m) ^ 2) m j).card) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 2 * X ≤ R → ∀ u : latticeComponent d → ℝ,
      u ∈ latticeHarmonicClass 0 (R / 2) →
      let E (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly (latticeComponent d) k,
        clusterBallVolumeL2 (latticeComponent d) r (u - w)
      ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
        E r ≤ K * (r / R) ^ (k + 1) * E R +
          K * r ^ (-(1 : ℝ)) * (r / R) * clusterBallVolumeL2 (latticeComponent d) R u := by
  obtain ⟨XW, CW, _, hCW, hW⟩ := exists_latticeNewtonVolumeExcessDecay k hX hκ₀ hCard
  obtain ⟨X₀, C₀, _, hC₀, h₀⟩ := exists_latticeNewtonVolumeExcessDecay 0 hX hκ₀ hCard
  obtain ⟨B₀, L, hB₀, hL, hCompare⟩ :=
    exists_clusterNewtonPolynomialComparison d k (κ := 1) one_pos hκ₀
  obtain ⟨D, hD, hTransfer⟩ :=
    excessDecay_le_of_basis_change k (α := 1) le_rfl hC₀.le hCW.le hL.le
  have hXpos := one_pos.trans_le hX
  let B := max B₀ (max (XW / X) (X₀ / X))
  have hB : 1 ≤ B := hB₀.trans (le_max_left _ _)
  have hXW : XW ≤ B * X := (div_le_iff₀ hXpos).1 ((le_max_left _ _).trans (le_max_right _ _))
  have hX₀ : X₀ ≤ B * X := (div_le_iff₀ hXpos).1 ((le_max_right _ _).trans (le_max_right _ _))
  have hXB : X ≤ B * X := le_mul_of_one_le_left hXpos.le hB
  let γ := (d : ℝ) / 2
  let K := (2 * B) ^ γ * (2 * B) ^ (k + 1) * max D 1
  have hK : 0 < K := by dsimp [K]; have := one_pos.trans_le hB; positivity
  refine ⟨K, hK, ?_⟩
  intro R hR u hu
  dsimp only
  intro r hr hrr
  let C := latticeComponent d
  let P := clusterLatticeNewtonHarmonicPoly C k
  let Q := clusterContinuumHarmonicPoly C k
  let F (t : ℝ) := ⨅ w : Q, clusterBallVolumeL2 C t (u - w)
  let W (t : ℝ) := ⨅ w : P, clusterBallVolumeL2 C t (u - w)
  let O (t : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C t (u - fun _ => a)
  let V := clusterBallVolumeL2 C R u
  have hF₀ (t : ℝ) : 0 ≤ F t := le_ciInf fun _ => Real.sqrt_nonneg _
  have hW₀ (t : ℝ) : 0 ≤ W t := le_ciInf fun _ => Real.sqrt_nonneg _
  have hO₀ : 0 ≤ O R := le_ciInf fun _ => Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hRpos : 0 < R := by linarith
  have hCompare' {t : ℝ} (ht : B * X ≤ t) (c : (Fin d →₀ ℕ) → ℝ) :=
    hCompare C (M := X) (by rw [max_eq_left hX]; exact
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le).trans ht) (hCard t (hXB.trans ht))
      (by simpa only [one_mul] using hCube) c
  have hFsmall (t : ℝ) (ht : B * X ≤ t) : F t ≤ (1 + L / t) * W t + L / t * O t := by
    have ht₀ := hXpos.trans_le (hXB.trans ht)
    apply clusterExcess_le_of_polynomial_comparison C Q P
      (clusterConstants_le_clusterContinuumHarmonicPoly C k)
      (clusterConstants_le_clusterLatticeNewtonHarmonicPoly C k) ht₀.le (by positivity) u
    intro w hw
    obtain ⟨c, hcw, hc⟩ := (mem_clusterLatticeNewtonHarmonicPoly_iff C k w).mp hw
    let p := polynomialOfLatticeNewtonCoefficients k c
    let v : C → ℝ := fun x => eval (fun i => (x.val i : ℝ)) p
    refine ⟨v, ⟨p, totalDegree_polynomialOfLatticeNewtonCoefficients_le k c,
      (polynomialLaplacian_polynomialOfLatticeNewtonCoefficients_eq_zero_iff k c).2 hc,
      fun _ => rfl⟩, ?_⟩
    rw [show w = fun x => latticeNewtonSum k c x.val from funext hcw]
    exact (hCompare' ht c).1
  have hWlarge (hBR : B * X ≤ R) : W R ≤ (1 + L / R) * F R + L / R * O R := by
    apply clusterExcess_le_of_polynomial_comparison C P Q
      (clusterConstants_le_clusterLatticeNewtonHarmonicPoly C k)
      (clusterConstants_le_clusterContinuumHarmonicPoly C k) hRpos.le (by positivity) u
    rintro w ⟨p, hp, hΔp, hw⟩
    let c := polynomialFactorialCoefficients p
    have he : polynomialOfLatticeNewtonCoefficients k c = p :=
      polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients k p hp
    let v : C → ℝ := fun x => latticeNewtonSum k c x.val
    have hv : v ∈ P := (mem_clusterLatticeNewtonHarmonicPoly_iff C k v).2
      ⟨c, fun _ => rfl, (polynomialLaplacian_polynomialOfLatticeNewtonCoefficients_eq_zero_iff k c).1
        (by rwa [he])⟩
    refine ⟨v, hv, ?_⟩
    rw [show w = fun x => eval (fun i => (x.val i : ℝ)) p from funext hw, ← he]
    exact (hCompare' hBR c).2.1
  have hWdecay (t : ℝ) (hRB : 2 * (B * X) ≤ R) (ht : B * X ≤ t) (htr : t ≤ R / 2) :
      W t ≤ CW * (t / R) ^ (k + 1) * W R := by
    unfold W P C
    rw [clusterLatticeNewtonHarmonicPoly_latticeComponent]
    exact hW R (by linarith) u hu t (hXW.trans ht) htr
  have hOdecay (t : ℝ) (hRB : 2 * (B * X) ≤ R) (ht : B * X ≤ t) (htr : t ≤ R / 2) :
      O t ≤ C₀ * (t / R) * O R := by
    have he := h₀ R (by linarith) u hu t (hX₀.trans ht) htr
    rw [latticeNewtonHarmonicPoly_degree_zero] at he
    change (⨅ w : clusterConstants C, clusterBallVolumeL2 C t (u - w)) ≤
      C₀ * (t / R) ^ (1 : ℕ) * ⨅ w : clusterConstants C, clusterBallVolumeL2 C R (u - w) at he
    rw [iInf_clusterConstants_volumeExcess, iInf_clusterConstants_volumeExcess, pow_one] at he
    exact he
  have hOR : O R ≤ V := by
    have he := clusterBallVolumeL2_iInf_le C R u 0
    simpa only [show (fun _ : C => (0 : ℝ)) = 0 from rfl, sub_zero] using he
  have hLarge (hRB : 2 * (B * X) ≤ R) {t : ℝ} (ht : B * X ≤ t) (htR : t ≤ R / 2) :
      F t ≤ D * (t / R) ^ (k + 1) * F R + D * t ^ (-(1 : ℝ)) * (t / R) * V := by
    have ht₁ := hX.trans (hXB.trans ht)
    have ht₀ := one_pos.trans_le ht₁
    have htR' : t ≤ R := by linarith
    have hBR := ht.trans htR'
    have hW' : W t ≤ CW * ((t / R) ^ (k + 1) * W R + t ^ (1 - (1 : ℝ)) * (O R / R)) :=
      (hWdecay t hRB ht htR).trans (by
        rw [mul_add, mul_assoc CW ((t / R) ^ (k + 1)) (W R)]
        have he : 0 ≤ CW * (t ^ (1 - (1 : ℝ)) * (O R / R)) :=
          mul_nonneg hCW.le (mul_nonneg (Real.rpow_nonneg ht₀.le _) (div_nonneg hO₀ hRpos.le))
        exact le_add_of_nonneg_right he)
    have h := hTransfer ht₁ htR' (hF₀ R) (hW₀ t) hO₀
      (hFsmall t ht) (hWlarge hBR) hW' (hOdecay t hRB ht htR)
    simp only [sub_self, Real.rpow_zero, one_mul] at h
    calc
      _ ≤ D * ((t / R) ^ (k + 1) * F R + O R / R) := h
      _ ≤ D * ((t / R) ^ (k + 1) * F R + V / R) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hOR hRpos.le)) hD.le
      _ = _ := by rw [Real.rpow_neg_one]; field_simp [ht₀.ne', hRpos.ne']
  have hMono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : F s ≤ (t / s) ^ γ * F t := by
    have he := iInf_clusterBallVolumeL2_le_of_leD C hs hst u (fun w : Q => w.val)
    rw [zero_add, ← rpow_half_eq_sqrt (div_nonneg (hs.le.trans hst) hs.le)] at he
    exact he
  exact excessDecay_of_enlarged_scale F (Nat.succ_pos k) (by dsimp [γ]; positivity)
    zero_le_one hXpos hB hD.le hV hF₀ (fun hs hst => hMono hs hst) hLarge hr hrr

/-- One deterministic scale gives the sampling density and the continuum excess decay in every
degree on the fully open lattice. -/
theorem exists_fullyOpenMesoscopicInputs [NeZero d] :
    ∃ X κ₀ : ℝ, 1 ≤ X ∧ 0 < κ₀ ∧
      (∀ r : ℝ, X ≤ r → κ₀ * r ^ d ≤ (componentEuclideanBall (latticeComponent d) 0 r).card) ∧
      (∀ (m : ℕ) (j : Vertex d), X ≤ (3 : ℝ) ^ m →
        (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
          (latticeEuclideanEmbedding (0 : Vertex d)) < ((3 : ℝ) ^ m) ^ 2) →
          (3 : ℝ) ^ (d * m) ≤
            (clusterCubePoints (latticeComponent d) 0 (((3 : ℝ) ^ m) ^ 2) m j).card) ∧
      ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
        ∀ (k : ℕ) (R : ℝ), 2 * X ≤ R → ∀ u : latticeComponent d → ℝ,
          IsHarmonicInBall (latticeComponent d) R u →
          let E (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly (latticeComponent d) k,
            clusterBallVolumeL2 (latticeComponent d) r (u - w)
          ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
            E r ≤ K k * (r / R) ^ (k + 1) * E R +
              K k * r ^ (-(1 : ℝ)) * (r / R) * clusterBallVolumeL2 (latticeComponent d) R u := by
  let X := 6 * Real.sqrt d + 6
  have hX : 1 ≤ X := by dsimp [X]; linarith [Real.sqrt_nonneg (d : ℝ)]
  let κ₀ := (2 / X) ^ d
  have hκ₀ : 0 < κ₀ := pow_pos (div_pos (by norm_num) (one_pos.trans_le hX)) _
  have hCard (r : ℝ) (hr : X ≤ r) :
      κ₀ * r ^ d ≤ (componentEuclideanBall (latticeComponent d) 0 r).card :=
    latticeComponent_ball_card_ge hr
  have hCube (m : ℕ) (j : Vertex d) (_ : X ≤ (3 : ℝ) ^ m)
      (hin : ∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
        (latticeEuclideanEmbedding (0 : Vertex d)) < ((3 : ℝ) ^ m) ^ 2) :
      (3 : ℝ) ^ (d * m) ≤
        (clusterCubePoints (latticeComponent d) 0 (((3 : ℝ) ^ m) ^ 2) m j).card :=
    latticeComponent_clusterCubePoints_card_ge m j hin
  choose K hK hDecay using fun k => exists_mesoscopicLatticeContinuumPolynomialDecay k hX hκ₀ hCard hCube
  refine ⟨X, κ₀, hX, hκ₀, hCard, hCube, K, hK, ?_⟩
  intro k R hR u hu
  exact hDecay k R hR u (IsHarmonicInBall.mem_latticeHarmonicClass (by linarith) hu)

end Rigidity.Proofs.Regularity
