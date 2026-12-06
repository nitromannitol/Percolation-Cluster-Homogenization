import PercolationClusterHomogenization.Proofs.Conductance.RegularityHarmonicEnv
import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousLiftError
import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousLiftExtension
import PercolationClusterHomogenization.Proofs.Regularity.LiftNormComparison
import PercolationClusterHomogenization.Proofs.Regularity.LiftTopDegree
import PercolationClusterHomogenization.Proofs.Regularity.PolynomialLinearCoefficients

/-!
# Lifts of harmonic polynomials on the open component with conductances

The weighted versions of the linear lifts of homogeneous harmonic polynomials to globally
harmonic functions (`ComponentPolynomialLifts`, `LinearHomogeneousClusterLift`,
`ComponentLiftTopDegree`): the unit statements with `envComponentGlobalHarmonic a C` in place of
`componentGlobalHarmonic C`. The estimates on the norms are those of the unit proofs, which do not
involve the conductances.
-/

namespace Rigidity.Conductance

open Finset LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.Regularity
  MvPolynomial

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The constant polynomials lift by evaluation, with zero approximation error. -/
noncomputable def envConstantHarmonicPolynomialLift (a : Environment d lam)
    (C : OpenComponent (openEdges a)) :
    homogeneousHarmonicPolynomials d 0 →ₗ[ℝ] envComponentGlobalHarmonic a C :=
  ((restrictContinuumPolynomialLinear C).comp (homogeneousHarmonicPolynomials d
      0).subtype).codRestrict _
    (fun p => by
      have hp := ((mem_homogeneousHarmonicPolynomials 0 p.val).1 p.property).1
      have hc := homogeneousComponent_eq_self hp
      rw [homogeneousComponent_zero] at hc
      have he (x : C) : restrictContinuumPolynomial C p.val x = coeff 0 p.val := by
        unfold restrictContinuumPolynomial
        calc
          _ = eval (fun i => (x.val i : ℝ)) (MvPolynomial.C (coeff 0 p.val)) := congrArg _ hc.symm
          _ = _ := eval_C _
      intro x
      change envComponentLaplacian a C (restrictContinuumPolynomial C p.val) x = 0
      simp [envComponentLaplacian, he])

/-- The constant polynomials lift by evaluation, with zero approximation error. -/
@[simp] theorem envConstantHarmonicPolynomialLift_apply (a : Environment d lam)
    (C : OpenComponent (openEdges a))
    (p : homogeneousHarmonicPolynomials d 0) :
    (envConstantHarmonicPolynomialLift a C p).val = restrictContinuumPolynomial C p.val := rfl

/-- Choosing global harmonic lifts on a finite basis gives a linear lift controlled by the
scaled coefficient norm. Its constant is uniform over configurations and start radii. -/
theorem exists_envLinearHomogeneousClusterLift (j : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Environment d lam) (C : OpenComponent (openEdges a)) (X δ : ℝ), 0 < X →
      (∀ p : homogeneousHarmonicPolynomials d j, ∃ u ∈ envComponentGlobalHarmonic a C,
        ∀ r, X ≤ r → componentBallL2 C 0 r (u - restrictContinuumPolynomial C p.val) ≤
          A * (1 + ‖continuumScaledCoefficients j p.val 1‖) * r ^ ((j : ℝ) - δ)) →
      ∃ H : homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C,
        ∀ (p : homogeneousHarmonicPolynomials d j) (r : ℝ), X ≤ r →
          componentBallL2 C 0 r ((H p).val - restrictContinuumPolynomial C p.val) ≤
            K * r ^ (-δ) * ‖continuumScaledCoefficients j p.val r‖ := by
  classical
  let V := homogeneousHarmonicPolynomials d j
  let b := Module.finBasis ℝ V
  have hDegree : V ≤ restrictTotalDegree (Fin d) ℝ j := by
    intro p hp
    rw [mem_restrictTotalDegree]
    have hpH := ((mem_homogeneousHarmonicPolynomials j p).1 hp).1
    by_cases hz : p = 0
    · simp [hz]
    · exact (hpH.totalDegree hz).le
  let encode := (continuumUnitCoefficients d j).comp (Submodule.inclusion hDegree)
  have hInjective : Function.Injective encode :=
    (continuumUnitCoefficients_injective d j).comp (Submodule.inclusion_injective hDegree)
  let cost (i : Fin (Module.finrank ℝ V)) := A * (1 + ‖encode (b i)‖)
  have hcost (i : Fin (Module.finrank ℝ V)) : 0 ≤ cost i := by dsimp only [cost]; positivity
  obtain ⟨K, hK, hLinear⟩ := exists_linear_lift_le_of_basis b encode hInjective cost hcost
  refine ⟨K, hK, ?_⟩
  intro a C X δ hX hApprox
  choose u hu hError using fun i => hApprox (b i)
  let P := (restrictContinuumPolynomialLinear C).comp V.subtype
  let e (r : ℝ) := r ^ ((j : ℝ) - δ)
  let u' (i : Fin (Module.finrank ℝ V)) : envComponentGlobalHarmonic a C := ⟨u i, hu i⟩
  obtain ⟨H, hH⟩ := hLinear (componentBallSeminorm C 0) (fun r a g => by
    simp only [componentBallSeminorm_apply, componentBallL2_smul]) P (envComponentGlobalHarmonic a
    C)
    X e (fun r hr => Real.rpow_nonneg (hX.trans_le hr).le _) u'
    (fun i r hr => hError i r hr)
  refine ⟨H, fun p r hr => ?_⟩
  have h := hH p r hr
  rw [mul_assoc] at h
  change componentBallL2 C 0 r ((H p).val - restrictContinuumPolynomial C p.val) ≤
    K * (r ^ ((j : ℝ) - δ) * ‖continuumScaledCoefficients j p.val 1‖) at h
  rw [rpow_sub_mul_norm_unitCoefficients j p (hX.trans_le hr), ← mul_assoc] at h
  exact h

/-- The sum of the homogeneous lifts, viewed as a linear map to the functions on the component. -/
noncomputable def envComponentPolynomialLift (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ)
    (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C) :
    harmonicPolynomials d k →ₗ[ℝ] (C → ℝ) :=
  harmonicPolynomialLift d k (fun j => (envComponentGlobalHarmonic a C).subtype.comp (H j))

/-- The image of the polynomial lift consists of globally harmonic functions. -/
theorem envComponentPolynomialLift_mem_globalHarmonic (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ)
    (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C)
    (p : harmonicPolynomials d k) :
    envComponentPolynomialLift a C k H p ∈ envComponentGlobalHarmonic a C := by
  simp only [envComponentPolynomialLift, harmonicPolynomialLift, LinearMap.sum_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]
  exact Submodule.sum_mem _ fun j _ => (H j (harmonicHomogeneousComponent d k j p)).property

/-- The homogeneous error bounds imply the relative polynomial error in the counting norm. -/
theorem exists_envComponentPolynomialLift_error_le [NeZero d] (k : ℕ)
    (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
      (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C)
      {r δ : ℝ}, 0 < r →
      (∀ j ≤ k, ∀ q : homogeneousHarmonicPolynomials d j,
        componentBallL2 C 0 r ((H j q).val - restrictContinuumPolynomial C q.val) ≤
          K j * r ^ (-δ) * ‖continuumScaledCoefficients j q.val r‖) →
      ∀ p : harmonicPolynomials d k,
        componentBallL2 C 0 r (envComponentPolynomialLift a C k H p - restrictContinuumPolynomial
        C p.val) ≤
          B * r ^ (-δ) * continuumBallSeminorm 0 r (continuumPolynomial p.val) := by
  obtain ⟨L, hL, hCoef⟩ := exists_continuumScaledCoefficients_le (d := d) k
  let A := ∑ j ∈ range (k + 1), K j
  have hA : 0 ≤ A := sum_nonneg fun j _ => hK j
  refine ⟨A * L, mul_nonneg hA hL.le, ?_⟩
  intro a C H r δ hr hErr p
  have h := harmonicPolynomialLift_error_le (componentBallSeminorm C 0)
    (restrictContinuumPolynomialLinear C) (fun j => (envComponentGlobalHarmonic a C).subtype.comp
    (H j))
    k K hK hr (by intro j hj q; exact hErr j hj q) p
  have hp := ((mem_harmonicPolynomials k p.val).1 p.property).1
  calc
    _ ≤ A * r ^ (-δ) * ‖continuumScaledCoefficients k p.val r‖ := h
    _ ≤ A * r ^ (-δ) * (L * continuumBallSeminorm 0 r (continuumPolynomial p.val)) :=
      mul_le_mul_of_nonneg_left (hCoef p.val hp r hr) (mul_nonneg hA (Real.rpow_nonneg hr.le _))
    _ = _ := by ring

/-- A uniform relative lifting error and polynomial sampling give comparison with the continuum
norm and degree-`k` growth of lifted polynomials beyond a deterministic multiple of the input
scale. -/
theorem exists_envComponentPolynomialLift_norm_growth [NeZero d] (k : ℕ)
    {L δ CU CL : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hCU : 0 ≤ CU) (hCL : 0 < CL) :
    ∃ B U V G : ℝ, 1 ≤ B ∧ 0 < U ∧ 0 < V ∧ 0 < G ∧
      ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
        (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C)
        (X : ℝ), 1 ≤ X →
        let N := clusterBallVolumeL2 C
        let A := fun r (p : harmonicPolynomials d k) =>
          continuumBallSeminorm 0 r (continuumPolynomial p.val)
        (∀ r p, X ≤ r → N r (restrictContinuumPolynomial C p.val) ≤ CU * A r p) →
        (∀ r p, X ≤ r → A r p ≤ CL * N r (restrictContinuumPolynomial C p.val)) →
        (∀ r p, X ≤ r → N r (envComponentPolynomialLift a C k H p - restrictContinuumPolynomial C
        p.val) ≤
          L * r ^ (-δ) * A r p) →
        (∀ r p, B * X ≤ r → N r (envComponentPolynomialLift a C k H p) ≤ U * A r p ∧
          A r p ≤ V * N r (envComponentPolynomialLift a C k H p)) ∧
        (∀ r s p, B * X ≤ r → r ≤ s →
          N s (envComponentPolynomialLift a C k H p) ≤ G * (s / r) ^ k *
            N r (envComponentPolynomialLift a C k H p)) := by
  obtain ⟨D, hD, hGrowth⟩ := exists_continuumBallSeminorm_polynomial_growth (d := d) k
  obtain ⟨B, hB, hNorm⟩ := exists_lift_norm_comparison (L := L) hL hCU hCL hδ
  let U := CU + L + 1
  let V := 2 * CL
  let G := U * D * V
  have hU : 0 < U := by dsimp [U]; linarith
  have hV : 0 < V := by positivity
  refine ⟨B, U, V, G, hB, hU, hV, by positivity, ?_⟩
  intro a C H X hX N A hUpper hLower hErr
  let N' := clusterBallVolumeSeminorm C
  have hN (r : ℝ) (hr : X ≤ r) (u : C → ℝ) : N' r u = N r u :=
    clusterBallVolumeSeminorm_apply C (zero_le_one.trans (hX.trans hr)) u
  have hCompare := hNorm N' A (fun p => restrictContinuumPolynomial C p.val)
    (envComponentPolynomialLift a C k H) X hX (fun r p _ => apply_nonneg _ _)
    (fun r p hr => by rw [hN r hr]; exact hUpper r p hr)
    (fun r p hr => by rw [hN r hr]; exact hLower r p hr)
    (fun r p hr => by rw [hN r hr]; exact hErr r p hr)
  have hXBX : X ≤ B * X := le_mul_of_one_le_left (zero_le_one.trans hX) hB
  have hC (r : ℝ) (p : harmonicPolynomials d k) (hr : B * X ≤ r) :
      N' r (envComponentPolynomialLift a C k H p) ≤ U * A r p ∧
        A r p ≤ V * N' r (envComponentPolynomialLift a C k H p) := by
    obtain ⟨hu, hv⟩ := hCompare r p hr
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by dsimp [U]; linarith)
      (apply_nonneg _ _)), hv⟩
  constructor
  · intro r p hr
    rw [← hN r (hXBX.trans hr)]
    exact hC r p hr
  · intro r s p hr hrs
    rw [← hN r (hXBX.trans hr), ← hN s ((hXBX.trans hr).trans hrs)]
    have hXpos : 0 < B * X := by positivity
    exact lift_norm_growth N' A (envComponentPolynomialLift a C k H) k hXpos hU.le hD.le hC
      (fun t T q ht hts => hGrowth q.val ((mem_harmonicPolynomials k _).1 q.property).1
        t T (hXpos.trans_le ht) hts) r s p hr hrs

private theorem envHomogeneousLift_eq_envComponentPolynomialLift (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (j : ℕ)
    (H : ∀ i, homogeneousHarmonicPolynomials d i →ₗ[ℝ] envComponentGlobalHarmonic a C)
    (q : homogeneousHarmonicPolynomials d j)
    (p : harmonicPolynomials d j) (hp : p.val = q.val) :
    (H j q).val = envComponentPolynomialLift a C j H p := by
  have hq := ((mem_homogeneousHarmonicPolynomials j q.val).1 q.property).1
  simp only [envComponentPolynomialLift, harmonicPolynomialLift, LinearMap.sum_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]
  rw [sum_eq_single j]
  · have he : harmonicHomogeneousComponent d j j p = q := by
      apply Subtype.ext
      simp only [harmonicHomogeneousComponent_val, hp, homogeneousComponent_eq_self hq]
    rw [he]
  · intro i _ hij
    have he : harmonicHomogeneousComponent d j i p = 0 := by
      apply Subtype.ext
      simp only [harmonicHomogeneousComponent_val, hp, Submodule.coe_zero,
        homogeneousComponent_of_mem hq, if_neg hij]
    simp [he]
  · simp

/-- Truncating the highest homogeneous term yields one lower-degree element whose error
on every smaller ball has the order of the omitted term. -/
theorem exists_envComponentPolynomialLift_drop_top_le [NeZero d] (k : ℕ) {U V : ℝ}
    (hU : 0 < U) (hV : 0 < V) :
    ∃ L : ℝ, 0 < L ∧ ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
      (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C)
      (X : ℝ), 0 < X →
      let T := envComponentPolynomialLift a C (k + 1) H
      let T₀ := envComponentPolynomialLift a C k H
      let N := componentBallL2 C 0
      let A := fun r (p : harmonicPolynomials d (k + 1)) =>
        continuumBallSeminorm 0 r (continuumPolynomial p.val)
      (∀ r p, X ≤ r → N r (T p) ≤ U * A r p ∧ A r p ≤ V * N r (T p)) →
      ∀ v ∈ T.range, ∀ s, X ≤ s → ∃ w ∈ T₀.range, ∀ r, X ≤ r → r ≤ s →
        N r (v - w) ≤ L * (r / s) ^ (k + 1) * N s v := by
  let j := k + 1
  let n : ℝ := Fintype.card (Fin d → Fin (j + 1))
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨K, hK, hCoef⟩ := exists_continuumScaledCoefficients_le (d := d) j
  refine ⟨(U * n) * (K * V), by positivity, ?_⟩
  intro a C H X hX T T₀ N A hBound v hv s hs
  obtain ⟨p, rfl⟩ := hv
  let q₀ : harmonicPolynomials d k :=
    ⟨p.val - homogeneousComponent (k + 1) p.val, sub_homogeneousComponent_mem_harmonicPolynomials p⟩
  refine ⟨T₀ q₀, ⟨q₀, rfl⟩, fun r hr _ => ?_⟩
  let J (i : ℕ) := (envComponentGlobalHarmonic a C).subtype.comp (H i)
  have hr₀ := hX.trans_le hr
  have hs₀ := hX.trans_le hs
  have hTop (q : homogeneousHarmonicPolynomials d j) :
      N r (J j q) ≤ (U * n) * ‖continuumScaledCoefficients j q.val r‖ := by
    have hq := (mem_homogeneousHarmonicPolynomials j _).1 q.property
    have hDeg : q.val.totalDegree ≤ j := by
      by_cases hz : q.val = 0
      · simp [hz]
      · exact (hq.1.totalDegree hz).le
    let p' : harmonicPolynomials d j := ⟨q.val, (mem_harmonicPolynomials j _).2 ⟨hDeg, hq.2⟩⟩
    change N r (H j q).val ≤ _
    rw [envHomogeneousLift_eq_envComponentPolynomialLift a C j H q p' rfl]
    exact ((hBound r p' hr).1.trans (mul_le_mul_of_nonneg_left
      (continuumBallSeminorm_polynomial_le j q.val hDeg hr₀) hU.le)).trans_eq (by ring)
  have hLow (p' : harmonicPolynomials d j) :
      ‖continuumScaledCoefficients j p'.val s‖ ≤ (K * V) * N s (T p') := by
    have hp := ((mem_harmonicPolynomials j _).1 p'.property).1
    exact ((hCoef p'.val hp s hs₀).trans
      (mul_le_mul_of_nonneg_left (hBound s p' hs).2 hK.le)).trans_eq (by ring)
  exact harmonicPolynomialLift_drop_top_le (componentBallSeminorm C 0) J k hr₀.le hs₀
    (mul_nonneg hU.le hn.le) hTop hLow p

end Rigidity.Conductance
