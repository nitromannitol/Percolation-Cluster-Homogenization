import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedDirichlet
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumAssembly
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedHomogenizedCommonScale
import PercolationClusterHomogenization.Proofs.Continuum.NarrowCellKernel

/-!
# Theorem 1 of Armstrong and Dario with the continuum homogenized solution

On the good event of Theorem 1 with the discrete homogenized solution
(`canonicalCubeHomogenizationError_holds`), the continuum homogenized solution `u_hom` is the
weak Dirichlet solution `v` on the open cube with the datum mollified by the narrow cell kernel,
continued to the closed cube by the datum (`exists_continuousOn_closure_of_sameTrace`). Its energy
is bounded by the higher integrability of its gradient
(`exists_mollifiedHomogenized_regularity_geometricMeyers_scale`), and its lattice samples are
compared with the discrete solution (`exists_sum_sq_discrete_sub_continuum_le`): with
`κ = min(1 − 2/r, 1 − 2/t)` and the layer scale `l = ⌊κ m/8⌋`, the layer integrals are bounded
by Hölder's inequality with the higher integrability of `∇v`, of the mollified datum and of the
lattice datum, and the comparison gives `Σ_{□_m} (u_d − u_hom)² ≤ C 9^m 3^{dm} M² 3^{-κm/4}`.
The triangle inequality with the discrete theorem gives the rate `min(α, κ/8)`.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Dirichlet

/-- **Armstrong and Dario, Theorem 1, in every dimension, with the continuum homogenized
solution**, for the exponent `p' > 2`: `ā = σ I` with `σ > 0`, and there are `s, α, C > 0`
and a random scale `𝒳 ≤ O_s(C)` such that for `3^m ≥ 𝒳` the partition event holds, `□_m` is
resolved and, for every `u` harmonic on `C_*(□_m)` at the vertices whose lattice neighbours lie
in `□_m`, there is a function `u_hom` on the real cube `Q = [-(3^m-1)/2, (3^m-1)/2]^d`,
continuous on `Q` and `ā`-harmonic in its interior (it agrees almost everywhere with a weak
Sobolev graph `v` solving the homogenized equation against every zero-trace graph), with
`u_hom = u` at the points of `C_*(□_m)` on the boundary of `Q`,
`|□_m|⁻¹ ∫_Q |∇u_hom|² ≤ C M²` and
`3^{-m} (|□_m|⁻¹ Σ_{C_*(□_m)} (u − u_hom)²)^{1/2} ≤ C 3^{-mα} M`, where `M = cubeGradNorm`. -/
def CubeContinuumHomogenizationError (d : ℕ) (p : unitInterval) (p' : ℝ) : Prop :=
  ∃ s α C σ : ℝ, 0 < s ∧ 0 < α ∧ 0 < C ∧ 0 < σ ∧
    cubeAhom (d := d) p = σ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧ IsOsBond d p X s C ∧
      ∀ᵐ ω ∂latticeBondLaw d p, ∀ m : ℕ, X ω ≤ 3 ^ m →
        PartitionEvent ω ∧ PartitionResolved ω ⟨m, 0⟩ ∧
          ∀ u : Vertex d → ℝ,
            (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x) ∈ cubeHarmonic ω ⟨m, 0⟩ →
            ∃ (uHom : Point d → ℝ)
              (v : WeakW1 (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) 2),
              ContinuousOn uHom
                (closure (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))) ∧
              v.value =ᵐ[volume.restrict
                (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))] uHom ∧
              IsHomogenizedHarmonic p v ∧
              (∀ x ∈ crossingClusterVertices ω ⟨m, 0⟩,
                x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube →
                  uHom (fun i => (x i : ℝ)) = u x) ∧
              (∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
                  ∑ i, v.grad i y ^ 2) / ((3 : ℝ) ^ m) ^ d ≤ C * cubeGradNorm ω m p' u ^ 2 ∧
              (3 : ℝ) ^ (-(m : ℝ)) *
                  √((∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩,
                      (u x - uHom (fun i => (x i : ℝ))) ^ 2) / ((3 : ℝ) ^ m) ^ d) ≤
                C * (3 : ℝ) ^ (-(α * m)) * cubeGradNorm ω m p' u

variable {d : ℕ}

/-- The lattice datum mollified by the narrow cell kernel, in coordinate space. -/
noncomputable abbrev narrowDatum (D : Finset (Vertex d)) (g : Vertex d → ℝ) : Point d → ℝ :=
  Rigidity.Continuum.cellMollification D g (Rigidity.Continuum.narrowCellKernel d).toFun ∘
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

theorem contDiff_narrowDatum (D : Finset (Vertex d)) (g : Vertex d → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (narrowDatum D g) :=
  (Rigidity.Continuum.contDiff_cellMollification D g
    (Rigidity.Continuum.narrowCellKernel d).smooth
    (Rigidity.Continuum.narrowCellKernel d).compactSupport).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff

theorem hasCompactSupport_narrowDatum (D : Finset (Vertex d)) (g : Vertex d → ℝ) :
    HasCompactSupport (narrowDatum D g) :=
  (Rigidity.Continuum.hasCompactSupport_cellMollification D g
    (Rigidity.Continuum.narrowCellKernel d)).comp_homeomorph
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph

theorem gradMagnitude_sq (g : Fin d → Point d → ℝ) (x : Point d) :
    gradMagnitude g x ^ 2 = ∑ i, g i x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sq_le_gradMagnitude_sq (g : Fin d → Point d → ℝ) (x : Point d) (i : Fin d) :
    g i x ^ 2 ≤ gradMagnitude g x ^ 2 := by
  rw [gradMagnitude_sq]
  exact Finset.single_le_sum (f := fun j => g j x ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem aestronglyMeasurable_gradMagnitude {μ : Measure (Point d)}
    {g : Fin d → Point d → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (gradMagnitude g) μ := by
  have hcont : Continuous fun y : Fin d → ℝ => Real.sqrt (∑ i, y i ^ 2) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
  have hpi : AEMeasurable (fun x : Point d => fun i => g i x) μ :=
    aemeasurable_pi_lambda _ fun i => (hg i).aemeasurable
  exact (hcont.measurable.comp_aemeasurable hpi).aestronglyMeasurable

/-- From a bound `S ≤ N (3^m)² (c M)²` to the normalized error form. -/
theorem error_form_le {S N c M : ℝ} (m : ℕ) (hN : 0 < N) (hc : 0 ≤ c)
    (hM : 0 ≤ M) (hS : S ≤ N * ((3 : ℝ) ^ m) ^ 2 * (c * M) ^ 2) :
    (3 : ℝ) ^ (-(m : ℝ)) * √(S / N) ≤ c * M := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h1 : S / N ≤ ((3 : ℝ) ^ m * (c * M)) ^ 2 := by
    rw [div_le_iff₀ hN]
    calc S ≤ N * ((3 : ℝ) ^ m) ^ 2 * (c * M) ^ 2 := hS
      _ = ((3 : ℝ) ^ m * (c * M)) ^ 2 * N := by ring
  have h2 : √(S / N) ≤ (3 : ℝ) ^ m * (c * M) :=
    Real.sqrt_le_sqrt h1 |>.trans_eq (Real.sqrt_sq (by positivity))
  have h3m : (3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ m = 1 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ h3.ne']
  calc (3 : ℝ) ^ (-(m : ℝ)) * √(S / N) ≤ (3 : ℝ) ^ (-(m : ℝ)) * ((3 : ℝ) ^ m * (c * M)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = c * M := by rw [← mul_assoc, h3m, one_mul]

/-- From the normalized error form to `S ≤ N (3^m)² (c M)²`. -/
theorem sq_sum_le_of_error_form {S N c M : ℝ} (m : ℕ) (hN : 0 < N) (hS0 : 0 ≤ S)
    (h : (3 : ℝ) ^ (-(m : ℝ)) * √(S / N) ≤ c * M) :
    S ≤ N * ((3 : ℝ) ^ m) ^ 2 * (c * M) ^ 2 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h3m : (3 : ℝ) ^ m * (3 : ℝ) ^ (-(m : ℝ)) = 1 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_cancel₀ h3.ne']
  have h1 : √(S / N) ≤ (3 : ℝ) ^ m * (c * M) := by
    calc √(S / N) = (3 : ℝ) ^ m * ((3 : ℝ) ^ (-(m : ℝ)) * √(S / N)) := by
          rw [← mul_assoc, h3m, one_mul]
      _ ≤ (3 : ℝ) ^ m * (c * M) := mul_le_mul_of_nonneg_left h h3.le
  have h2 : S / N ≤ ((3 : ℝ) ^ m * (c * M)) ^ 2 := by
    have hsq := Real.sq_sqrt (div_nonneg hS0 hN.le)
    rw [← hsq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [div_le_iff₀ hN] at h2
  calc S ≤ ((3 : ℝ) ^ m * (c * M)) ^ 2 * N := h2
    _ = N * ((3 : ℝ) ^ m) ^ 2 * (c * M) ^ 2 := by ring

/-- The volume of the open origin cube is at most `3^{dm}`. -/
theorem toReal_volume_triadicOpenCube_le (m : ℕ) :
    (volume (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))).toReal ≤
      ((3 : ℝ) ^ m) ^ d := by
  rw [volume_triadicOpenCube, ENNReal.toReal_pow, ENNReal.toReal_ofReal]
  · exact pow_le_pow_left₀ (by
      have : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      linarith) (by linarith) d
  · have : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    linarith

/-- The energy of a graph on the open origin cube from a normalized power bound of its gradient,
`r > 2`. -/
theorem setIntegral_sum_sq_grad_le {m : ℕ} {r A : ℝ} (hr : 2 < r) (hA : 0 ≤ A)
    (v : WeakW1 (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) 2)
    (h : normalizedPower m (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) r
      (gradMagnitude v.grad) ≤ ENNReal.ofReal A) :
    ∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
      ∑ i, v.grad i y ^ 2 ≤ ((3 : ℝ) ^ m) ^ d * A ^ 2 := by
  have hNpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  have h3dm : (3 : ℝ) ^ (d * m) = ((3 : ℝ) ^ m) ^ d := by rw [← pow_mul, mul_comm]
  have hGv : AEStronglyMeasurable (gradMagnitude v.grad)
      (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))) :=
    aestronglyMeasurable_gradMagnitude fun i => (v.grad_memLp i).aestronglyMeasurable
  have h1 := setIntegral_sq_le_of_volume_le (subset_refl _)
    (volume_triadicOpenCube_ne_top m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) hGv hr hA h
    (toReal_volume_triadicOpenCube_le m)
  rw [h3dm, cube_factor_eq hNpos] at h1
  calc ∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
        ∑ i, v.grad i y ^ 2
      = ∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
          gradMagnitude v.grad y ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => (gradMagnitude_sq _ _).symm)
    _ ≤ _ := h1

/-- **The layer scale** `l = ⌊κ m/8⌋`: for `0 < κ ≤ 1` and `16/κ ≤ m`, `2 ≤ l ≤ m` with the
rates `81^l ρ^κ ≤ 3^{-κm/4}`, `9^l ρ^κ ≤ 3^{-κm/4}` and `9^{-l} ≤ 9·3^{-κm/4}`,
`ρ = 3^l/3^m`. -/
theorem exists_layer_scale {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {m : ℕ}
    (hm : (16 : ℝ) / κ ≤ m) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ m ∧
      (81 : ℝ) ^ l * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ ≤ (3 : ℝ) ^ (-(κ / 4 * m)) ∧
      (9 : ℝ) ^ l * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ ≤ (3 : ℝ) ^ (-(κ / 4 * m)) ∧
      ((1 : ℝ) / 9) ^ l ≤ 9 * (3 : ℝ) ^ (-(κ / 4 * m)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨⌊κ / 8 * (m : ℝ)⌋₊, ?_, ?_, rate_layer_le hκ0 hκ1 m, ?_, rate_shell_le κ m⟩
  · apply Nat.le_floor
    have h16 : 16 ≤ (m : ℝ) * κ := (div_le_iff₀ hκ0).1 hm
    push_cast
    linarith
  · have h1 : (⌊κ / 8 * (m : ℝ)⌋₊ : ℝ) ≤ κ / 8 * m := Nat.floor_le (by positivity)
    have h2 : κ / 8 * (m : ℝ) ≤ m := by nlinarith
    exact_mod_cast h1.trans h2
  · refine le_trans ?_ (rate_layer_le hκ0 hκ1 m)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (Real.rpow_nonneg (by positivity) _)

/-- **The layer integrals at the faces of the origin cube**, summed over the coordinates. -/
theorem sum_slab_integrals_le (hd : 0 < d) {m l : ℕ} {r t κ Av AF : ℝ} (hr : 2 < r)
    (ht : 2 < t) (hκr : κ ≤ 1 - 2 / r) (hκt : κ ≤ 1 - 2 / t) (hlm : l ≤ m) (hAv : 0 ≤ Av)
    (hAF : 0 ≤ AF) (v : WeakW1 (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) 2)
    {F : Point d → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hvreg : normalizedPower m (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) r
      (gradMagnitude v.grad) ≤ ENNReal.ofReal Av)
    (hFreg : normalizedPower m (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) t
      (gradMagnitude fun i => partialDeriv i F) ≤ ENNReal.ofReal AF) :
    ∑ i : Fin d,
      ((∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
          {q : Point d | 1 * q i < -(((3 : ℝ) ^ m - 1) / 2) + 2 * ((3 : ℝ) ^ l + 2)}.indicator
            (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) +
        ∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
          {q : Point d | -1 * q i < -(-(((3 : ℝ) ^ m - 1) / 2) + ((3 : ℝ) ^ m - 1)) +
              2 * ((3 : ℝ) ^ l + 2)}.indicator
            (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) ≤
      d * (24 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ * ((3 : ℝ) ^ m) ^ d * (Av ^ 2 + AF ^ 2)) := by
  have hρ0 : (0 : ℝ) < (3 : ℝ) ^ l / (3 : ℝ) ^ m := by positivity
  have hρ1 : (3 : ℝ) ^ l / (3 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hlm
  have hψ : ∀ i, MemLp (partialDeriv i F) 2
      (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))) :=
    fun i => (cubeSmoothGraph m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) F hF hFc).grad_memLp i
  have hGv : AEStronglyMeasurable (gradMagnitude v.grad)
      (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))) :=
    aestronglyMeasurable_gradMagnitude fun i => (v.grad_memLp i).aestronglyMeasurable
  have hGF : AEStronglyMeasurable (gradMagnitude fun i => partialDeriv i F)
      (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))) :=
    aestronglyMeasurable_gradMagnitude fun i => (hψ i).aestronglyMeasurable
  have hGv2 : IntegrableOn (fun x => gradMagnitude v.grad x ^ 2)
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) :=
    (integrable_finsetSum _ fun j _ => (v.grad_memLp j).integrable_sq).congr
      (Filter.Eventually.of_forall fun x => by
        simp only
        rw [gradMagnitude_sq])
  have hGF2 : IntegrableOn (fun x => gradMagnitude (fun i => partialDeriv i F) x ^ 2)
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) :=
    (integrable_finsetSum _ fun j _ => (hψ j).integrable_sq).congr
      (Filter.Eventually.of_forall fun x => by
        simp only
        rw [gradMagnitude_sq])
  have hslab : ∀ (i : Fin d) {s c : ℝ}, ((s = 1 ∧ c = -(((3 : ℝ) ^ m - 1) / 2)) ∨
        (s = -1 ∧ c = -(-(((3 : ℝ) ^ m - 1) / 2) + ((3 : ℝ) ^ m - 1)))) →
      ∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
        {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}.indicator
          (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x ≤
        12 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ * ((3 : ℝ) ^ m) ^ d * (Av ^ 2 + AF ^ 2) :=
    fun i _ _ hsc => continuum_slab_integral_le hd (m := m) (l := l) hr ht hκr hκt rfl hρ0 hρ1
      hAv hAF (φ := v.grad i) (ψ := partialDeriv i F) (v.grad_memLp i) (hψ i) hGv hGF hGv2 hGF2
      (fun x => sq_le_gradMagnitude_sq v.grad x i)
      (fun x => sq_le_gradMagnitude_sq (fun j => partialDeriv j F) x i) hvreg hFreg i hsc
  refine (Finset.sum_le_sum fun i _ => add_le_add (hslab i (Or.inl ⟨rfl, rfl⟩))
    (hslab i (Or.inr ⟨rfl, rfl⟩))).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `(A M^t)^{2/t} = A^{2/t} M²`. -/
theorem mul_rpow_two_div {A M t : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (ht : 0 < t) :
    (A * M ^ t) ^ (2 / t) = A ^ (2 / t) * M ^ 2 := by
  rw [Real.mul_rpow hA (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show t * (2 / t) = 2 by field_simp, Real.rpow_two]

/-- **The discrete and the continuum Dirichlet solutions on the origin cube, with the rate.**
With `κ ≤ 1 − 2/r, 1 − 2/t`, `16/κ ≤ m`, the normalized `L^r` norm of `∇v` at most `A_v`, the
normalized `L^t` norm of `∇F` at most `A_F` and the normalized sum of the `t`-th powers of the
edge differences of the datum at most `B`:
`Σ_{□_m} (u_d − u)² ≤ 3^{dm} 9^m 3^{-κm/4} K'`, with `K'` explicit in `A_v, A_F, B^{2/t}`. -/
theorem exists_sum_sq_discrete_sub_continuum_rate_le (d : ℕ) (hd : 0 < d) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ (m : ℕ) {r t κ Av AF B : ℝ}, 2 < r → 2 < t → 0 < κ →
      κ ≤ 1 - 2 / r → κ ≤ 1 - 2 / t → (16 : ℝ) / κ ≤ m → 0 ≤ Av → 0 ≤ AF → 0 ≤ B →
      ∀ (g ud : Vertex d → ℝ),
      (∀ x ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube,
        condLaplacian (constCond fun _ => (1 : ℝ)) ud x = 0) →
      (∀ x, x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube → ud x = g x) →
      ∀ (F : Point d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F),
      (∀ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∀ q : Point d,
        (∀ i, |q i - (z i : ℝ)| ≤ 1 / 4) → F q = g z) →
      ∀ u : Point d → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) u (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
        (∀ y ∈ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
          ∑ i, partialDeriv i (partialDeriv i u) y = 0) →
        (∀ q, q ∉ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) → u q = F q) →
        ∀ v : WeakW1 (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) 2,
          v.value =ᵐ[volume.restrict (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)))] u →
          graph v - graph (cubeSmoothGraph m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) F hF hFc) ∈
            zeroTraceSubmodule (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
          normalizedPower m (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) r
            (gradMagnitude v.grad) ≤ ENNReal.ofReal Av →
          normalizedPower m (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) t
            (gradMagnitude fun i => partialDeriv i F) ≤ ENNReal.ofReal AF →
          (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
            (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
              |g (x + unit j) - g x| ^ t else 0)) / ((3 : ℝ) ^ m) ^ d ≤ B →
          ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
              (ud x - u (fun i => (x i : ℝ))) ^ 2 ≤
            ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ (-(κ / 4 * m)) *
              (2 * (4 * (36 * (d : ℝ) ^ 2 * (K * 36 * (24 * d * (Av ^ 2 + AF ^ 2))) +
                8 * d * (4 * (d : ℝ) ^ 2 * B ^ (2 / t))) + 96 * (C * Av ^ 2) * 9)) := by
  obtain ⟨K, C, hK, hC, hcomp⟩ := exists_sum_sq_discrete_sub_continuum_le d hd
  refine ⟨K, C, hK, hC, ?_⟩
  intro m r t κ Av AF B hr ht hκ0 hκr hκt hm hAv hAF hB g ud hud hudg F hF hFc hFg u hu hΔ hout
    v hv hz hvreg hFreg hdat
  have hκ1 : κ ≤ 1 := hκr.trans (by
    have : 0 ≤ 2 / r := by positivity
    linarith)
  obtain ⟨l, hl2, hlm, hr1, hr3, hr2⟩ := exists_layer_scale hκ0 hκ1 hm
  have hQo := isOpen_triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
  have hQfin := volume_triadicOpenCube_ne_top m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
  -- the energy of `u`
  have hgall := ae_all_iff.2 fun j : Fin d => ae_eq_partialDeriv_of_ae_eq hQo hQfin hu hv j
  have hE : IntegrableOn (fun y => ∑ j : Fin d, partialDeriv j u y ^ 2)
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) := by
    have hsum : Integrable (fun y => ∑ j : Fin d, v.grad j y ^ 2)
        (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))) :=
      integrable_finsetSum Finset.univ fun j _ => (v.grad_memLp j).integrable_sq
    refine hsum.congr ?_
    filter_upwards [hgall] with y hy
    simp only [hy]
  have hEint : ∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
      ∑ j : Fin d, partialDeriv j u y ^ 2 ≤ ((3 : ℝ) ^ m) ^ d * Av ^ 2 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (setIntegral_sum_sq_grad_le hr hAv v hvreg)
    filter_upwards [hgall] with y hy
    simp only [hy]
  -- the comparison and its terms
  have hcmp := hcomp m l hl2 g ud hud hudg F hF hFc hFg u hu hΔ hout hE v hv hz
  have hJ := sum_slab_integrals_le hd (l := l) hr ht hκr hκt hlm hAv hAF v hF hFc hvreg hFreg
  have hG := lattice_edge_layer_le hd hlm g ht hκt hB hdat
  have hh2 : (2 * ((3 : ℝ) ^ l + 2)) ^ 2 ≤ 36 * (9 : ℝ) ^ l := by
    have h1 : (1 : ℝ) ≤ 3 ^ l := one_le_pow₀ (by norm_num)
    have e : (9 : ℝ) ^ l = ((3 : ℝ) ^ l) ^ 2 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    nlinarith
  have h9 : (9 : ℝ) ^ m = ((3 : ℝ) ^ m) ^ 2 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have hL81 : (81 : ℝ) ^ l = (9 : ℝ) ^ l * (9 : ℝ) ^ l := by
    rw [← mul_pow]
    norm_num
  refine (comparison_algebra (by positivity) (by positivity) hK hC (by positivity)
    (by positivity) (Real.rpow_nonneg hB _) hcmp hh2 hJ hG hEint
    (Finset.sum_nonneg fun i _ => add_nonneg
      (integral_nonneg fun x => Set.indicator_nonneg (fun q _ => sq_nonneg _) x)
      (integral_nonneg fun x => Set.indicator_nonneg (fun q _ => sq_nonneg _) x))
    (by positivity) hr1 hL81 hr3 hr2).trans (le_of_eq ?_)
  rw [h9]
  ring

/-- **The triangle inequality for the error**: from the discrete theorem with the rate `α₁` and
the comparison with the rate `κ/8`, the rate `min(α₁, κ/8)`. -/
theorem error_combine {A B : Finset (Vertex d)} (hAB : A ⊆ B) (f g : Vertex d → ℝ)
    (h : Point d → ℝ) {m : ℕ} {C1 α1 cc κ M : ℝ} (hM : 0 ≤ M) (hcc : 0 ≤ cc)
    (h1 : (3 : ℝ) ^ (-(m : ℝ)) * √((∑ x ∈ A, (f x - g x) ^ 2) / ((3 : ℝ) ^ m) ^ d) ≤
      C1 * (3 : ℝ) ^ (-(α1 * m)) * M)
    (h2 : ∑ x ∈ B, (g x - h (fun i => (x i : ℝ))) ^ 2 ≤
      ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ (-(κ / 4 * m)) * (cc * M ^ 2)) :
    (3 : ℝ) ^ (-(m : ℝ)) *
        √((∑ x ∈ A, (f x - h (fun i => (x i : ℝ))) ^ 2) / ((3 : ℝ) ^ m) ^ d) ≤
      √(2 * C1 ^ 2 + 2 * cc) * (3 : ℝ) ^ (-(min α1 (κ / 8) * m)) * M := by
  have hNpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (3 : ℝ) ^ (-(min α1 (κ / 8) * m)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hS1 := sq_sum_le_of_error_form m hNpos
    (Finset.sum_nonneg fun x _ => sq_nonneg (f x - g x)) h1
  have hα : (3 : ℝ) ^ (-(α1 * m)) ≤ R := by
    rw [hR]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right (min_le_left α1 (κ / 8)) hm0
    linarith
  have hκ : (3 : ℝ) ^ (-(κ / 4 * m)) ≤ R ^ 2 := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right (min_le_right α1 (κ / 8)) hm0
    push_cast
    linarith
  have htri : ∑ x ∈ A, (f x - h (fun i => (x i : ℝ))) ^ 2 ≤
      2 * ∑ x ∈ A, (f x - g x) ^ 2 + 2 * ∑ x ∈ B, (g x - h (fun i => (x i : ℝ))) ^ 2 := by
    have hsub : ∑ x ∈ A, (g x - h (fun i => (x i : ℝ))) ^ 2 ≤
        ∑ x ∈ B, (g x - h (fun i => (x i : ℝ))) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ => sq_nonneg _
    have hpt : ∑ x ∈ A, (f x - h (fun i => (x i : ℝ))) ^ 2 ≤
        ∑ x ∈ A, (2 * (f x - g x) ^ 2 + 2 * (g x - h (fun i => (x i : ℝ))) ^ 2) :=
      Finset.sum_le_sum fun x _ => by
        nlinarith [sq_nonneg (f x - 2 * g x + h (fun i => (x i : ℝ)))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hpt
    linarith
  rw [← hR]
  refine error_form_le m hNpos (mul_nonneg (Real.sqrt_nonneg _) hR0) hM ?_
  have hX : (√(2 * C1 ^ 2 + 2 * cc) * R * M) ^ 2 = (2 * C1 ^ 2 + 2 * cc) * R ^ 2 * M ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hX]
  have hα2 : ((3 : ℝ) ^ (-(α1 * m))) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hα 2
  have hP0 : 0 ≤ ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 := by positivity
  have k1 : ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * (C1 * (3 : ℝ) ^ (-(α1 * m)) * M) ^ 2 ≤
      ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * (C1 ^ 2 * R ^ 2 * M ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hP0
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2 (sq_nonneg _)) (sq_nonneg _)
  have k2 : ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ (-(κ / 4 * m)) * (cc * M ^ 2) ≤
      ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * R ^ 2 * (cc * M ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ hP0) (by positivity)
  linarith

/-- **Armstrong and Dario, Theorem 1, in every dimension `d ≥ 2`, with the continuum
homogenized solution**, for every `𝔭_c(d) < p` and every exponent `p' > 2`. -/
theorem cubeContinuumHomogenizationError_holds {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) {p' : ℝ} (hp' : 2 < p') :
    CubeContinuumHomogenizationError d p p' := by
  have hd0 : 0 < d := by omega
  -- the discrete theorem
  obtain ⟨s1, α1, C1, σ, hs1, hα1, hC1, hσ, hA, X1, hX1m, hX10, hX1os, hX1⟩ :=
    canonicalCubeHomogenizationError_holds hd hpc hp'
  -- the higher integrability of the continuum solution
  obtain ⟨r, hr2, -, CMv, hCMv, hreg⟩ :=
    Rigidity.Continuum.exists_mollifiedHomogenized_regularity_geometricMeyers_scale hd hp'
  obtain ⟨ε2, CM2, K2, s2, θ2, -, -, hK2, hs2, hθ2, X2, hX2m, hX20, hX2os, hX2⟩ :=
    hreg p hpc (Rigidity.Continuum.narrowCellKernel d)
  -- the higher integrability of the mollified datum
  obtain ⟨ε3, CM3, K3, s3, θ3, -, -, hK3, hs3, hθ3, X3, hX3m, hX30, hX3os, hX3⟩ :=
    Rigidity.Continuum.exists_mollifiedCubeDatumGraph_gradient_geometricMeyers_scale hd hpc hp'
      (Rigidity.Continuum.narrowCellKernel d)
  -- the higher integrability of the lattice datum
  have ht2 : 2 < (p' + 2) / 2 := by linarith
  have htp : (p' + 2) / 2 < p' := by linarith
  have hqt : 0 < p' - (p' + 2) / 2 := by linarith
  have hqt' : 1 ≤ p' / (p' - (p' + 2) / 2) := by rw [le_div_iff₀ hqt]; linarith
  have hdR2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s4, C4, hs4, hC4, X4, hX4m, hX40, hX4os, hX4⟩ :=
    cubeMinimalScales_holds hd hpc (((p' + 2) / 2 * (d : ℝ) - 1) * (p' / (p' - (p' + 2) / 2)))
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hqt')
  obtain ⟨s5, C5, hs5, hC5, X5, hX5m, hX50, hX5os, hX5⟩ :=
    cubeMinimalScales_holds hd hpc (((p' + 2) / 2 * (d : ℝ)) * (p' / (p' - (p' + 2) / 2)) + d) (by
      have : 0 ≤ ((p' + 2) / 2 * (d : ℝ)) * (p' / (p' - (p' + 2) / 2)) := by positivity
      linarith)
  -- the comparison
  obtain ⟨Kn, Cs, hKn, hCs, hrate⟩ := exists_sum_sq_discrete_sub_continuum_rate_le d hd0
  -- the exponent of the layer estimates
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (1 - 2 / r) (1 - 2 / ((p' + 2) / 2)) := ⟨_, rfl⟩
  have hκr : κ ≤ 1 - 2 / r := hκdef ▸ min_le_left _ _
  have hκt : κ ≤ 1 - 2 / ((p' + 2) / 2) := hκdef ▸ min_le_right _ _
  have hκ0 : 0 < κ := by
    rw [hκdef]
    refine lt_min ?_ ?_
    · rw [sub_pos, div_lt_one (by linarith)]
      exact hr2
    · rw [sub_pos, div_lt_one (by linarith)]
      exact ht2
  -- the constants
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, m0 = ⌈16 / κ⌉₊ := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℝ, cv = CMv.toReal * K2 := ⟨_, rfl⟩
  have hcv0 : 0 ≤ cv := by rw [hcv]; exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
  have hK30 : 0 ≤ K3 := by linarith
  obtain ⟨At, hAt⟩ : ∃ At : ℝ, At = cubeDatumConst d ((p' + 2) / 2) p' (max C4 C5) := ⟨_, rfl⟩
  have hAt0 : 0 ≤ At := by
    rw [hAt]
    exact cubeDatumConst_nonneg (le_max_of_le_left hC4.le)
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ, Ka = 36 * (d : ℝ) ^ 2 * (Kn * 36 * (24 * d * (cv ^ 2 + K3 ^ 2))) +
      8 * d * (4 * (d : ℝ) ^ 2 * At ^ (2 / ((p' + 2) / 2))) := ⟨_, rfl⟩
  have hKa0 : 0 ≤ Ka := by rw [hKa]; positivity
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = 2 * (4 * Ka + 96 * (Cs * cv ^ 2) * 9) := ⟨_, rfl⟩
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = √(2 * C1 ^ 2 + 2 * cc) := ⟨_, rfl⟩
  -- the random scale
  have hmeas := (((hX1m.max hX2m).max hX3m).max hX4m).max hX5m
  obtain ⟨θa, hθa, hosa⟩ := IsOsBond.exists_max hs1 hs2 hC1 hθ2 hX1m hX2m hX1os hX2os
  obtain ⟨θb, hθb, hosb⟩ := IsOsBond.exists_max (lt_min hs1 hs2) hs3 hθa hθ3
    (hX1m.max hX2m) hX3m hosa hX3os
  obtain ⟨θc, hθc, hosc⟩ := IsOsBond.exists_max (lt_min (lt_min hs1 hs2) hs3) hs4 hθb hC4
    ((hX1m.max hX2m).max hX3m) hX4m hosb hX4os
  obtain ⟨θd, hθd, hosd⟩ := IsOsBond.exists_max (lt_min (lt_min (lt_min hs1 hs2) hs3) hs4) hs5
    hθc hC5 (((hX1m.max hX2m).max hX3m).max hX4m) hX5m hosc hX5os
  obtain ⟨θe, hθe, hose⟩ := IsOsBond.exists_max
    (lt_min (lt_min (lt_min (lt_min hs1 hs2) hs3) hs4) hs5) one_pos hθd
    (by positivity : (0 : ℝ) < 3 ^ m0 * 3 ^ (1 / (1 : ℝ))) hmeas measurable_const hosd
    (Rigidity.Proofs.S2.isOsBond_const (d := d) (p := p) (by positivity : (0 : ℝ) < 3 ^ m0)
      one_pos)
  have hsX0 : 0 < min (min (min (min (min s1 s2) s3) s4) s5) 1 :=
    lt_min (lt_min (lt_min (lt_min (lt_min hs1 hs2) hs3) hs4) hs5) one_pos
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = max (max (cv ^ 2) Ce) θe := ⟨_, rfl⟩
  have hCf0 : 0 < Cf := by rw [hCf]; exact lt_of_lt_of_le hθe (le_max_right _ _)
  have hCfv : cv ^ 2 ≤ Cf := by rw [hCf]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hCfe : Ce ≤ Cf := by rw [hCf]; exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨min (min (min (min (min s1 s2) s3) s4) s5) 1, min α1 (κ / 8), Cf, σ, hsX0,
    lt_min hα1 (by positivity), hCf0, hσ, hA,
    fun ω => max (max (max (max (max (X1 ω) (X2 ω)) (X3 ω)) (X4 ω)) (X5 ω)) (3 ^ m0),
    hmeas.max measurable_const, fun ω => le_max_of_le_right (by positivity),
    Rigidity.Proofs.S2.IsOsBond.mono_scale hsX0 hθe
      (by rw [hCf]; exact le_max_right _ _) (hmeas.max measurable_const) hose, ?_⟩
  filter_upwards [hX1, hX2, hX3, hX4, hX5] with ω h1 h2 h3 h4 h5
  intro m hXm
  simp only [max_le_iff] at hXm
  obtain ⟨⟨⟨⟨⟨h1m, h2m⟩, h3m⟩, h4m⟩, h5m⟩, h0m⟩ := hXm
  have hmm0 : m0 ≤ m := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h0m
  obtain ⟨hP, hU, hcan⟩ := h1 m h1m
  obtain ⟨hP2, -, hreg2⟩ := h2
  obtain ⟨hU2, hreg2m⟩ := hreg2 m h2m
  obtain ⟨hP3, -, hdat3⟩ := h3
  obtain ⟨hU3, hdat3m⟩ := hdat3 m h3m
  have hmom4 := (h4 m h4m).1
  have hmom5 := (h5 m h5m).1
  refine ⟨hP, hU, fun u hu => ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = cubeGradNorm ω m p' u := ⟨_, rfl⟩
  rw [← hMdef]
  have hM0 : 0 ≤ M := hMdef ▸ cubeGradNorm_nonneg ω m p' u
  have hNpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  -- the discrete solution
  obtain ⟨hlap, hbd, -, herr⟩ := hcan u hu
  rw [← hMdef] at herr
  -- the higher integrability of the lattice datum
  have hdt := sum_abs_grad_cubeDatum_rpow_div_le hd0 hP hU (s := (p' + 2) / 2) (p' := p')
    (CM := max C4 C5) (by linarith) htp (hmom4.trans (le_max_left _ _))
    (hmom5.trans (le_max_right _ _)) u
  rw [← hMdef, ← hAt] at hdt
  -- the continuum solution
  have hFs := contDiff_narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices
    (cubeDatum hd0 hP m hU u)
  have hFc := hasCompactSupport_narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices
    (cubeDatum hd0 hP m hU u)
  have hFg : ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∀ q : Point d,
      (∀ i, |q i - (z i : ℝ)| ≤ 1 / 4) →
        narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices (cubeDatum hd0 hP m hU u) q =
          cubeDatum hd0 hP m hU u z :=
    fun z hz q hq => Rigidity.Continuum.cellMollification_narrow_comp_eq _ hz hq
  obtain ⟨v, hvsame, hvharm⟩ := exists_sameTrace_isHomogenizedHarmonic hd hpc m
    (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
    (weakW1_mono_exponent (Rigidity.Continuum.mollifiedCubeDatumGraph hd0 hP2 m hU2 u
      (Rigidity.Continuum.narrowCellKernel d) (ENNReal.ofReal ((p' + 2) / 2))) (by
        simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ (p' + 2) / 2 by linarith)))
  obtain ⟨-, hvreg, -⟩ := hreg2m u v hvsame hvharm
  have hdat := hdat3m u
  rw [← hMdef] at hvreg hdat
  obtain ⟨c, hc, hcs⟩ := isScalarHarmonic_of_isHomogenizedHarmonic hd hpc v hvharm
  have hsame' : SameTrace v (cubeSmoothGraph m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
      (narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices (cubeDatum hd0 hP m hU u))
      hFs hFc) := hvsame
  obtain ⟨uc, huccont, hucout, hvuc, hucs, huch⟩ :=
    exists_continuousOn_closure_of_sameTrace hd0 hFs hFc hc.ne' hcs hsame'
  -- the higher integrability of the continuum solution in real form
  have hvreg' : normalizedPower m (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
      r (gradMagnitude v.grad) ≤ ENNReal.ofReal (cv * M) := by
    refine hvreg.trans (le_of_eq ?_)
    rw [hcv, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCMv.ne]
  -- the comparison of the discrete and the continuum solutions
  have hm16 : (16 : ℝ) / κ ≤ m := by
    have h1 : (16 : ℝ) / κ ≤ (m0 : ℝ) := by
      rw [hm0]
      exact Nat.le_ceil _
    exact h1.trans (by exact_mod_cast hmm0)
  have hS := hrate m hr2 ht2 hκ0 hκr hκt hm16 (mul_nonneg hcv0 hM0) (mul_nonneg hK30 hM0)
    (mul_nonneg hAt0 (Real.rpow_nonneg hM0 ((p' + 2) / 2))) (cubeDatum hd0 hP m hU u)
    (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u))
    hlap (fun x hx => dirichletSolution_eq_of_not_mem _ _ _ hx) _ hFs hFc hFg uc hucs huch
    hucout v hvuc (mem_zeroTraceSubmodule.mpr hsame') hvreg' hdat hdt
  have hS' : ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
      (dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u) x -
          uc (fun i => (x i : ℝ))) ^ 2 ≤
      ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ (-(κ / 4 * m)) * (cc * M ^ 2) := by
    refine hS.trans (le_of_eq ?_)
    rw [mul_rpow_two_div (t := (p' + 2) / 2) hAt0 hM0 (by linarith), hcc, hKa]
    ring
  refine ⟨uc, v, huccont, hvuc, hvharm, ?_, ?_, ?_⟩
  · -- the boundary values
    intro x hx hxi
    have hxQ : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices :=
      ((⟨m, 0⟩ : TriadicCube d).mem_toIntegerCube_vertices x).mpr
        ((⟨m, 0⟩ : TriadicCube d).crossingCluster_subset ω (mem_crossingClusterVertices.mp hx))
    rw [hucout _ (not_mem_triadicOpenCube_of_not_mem_cubeInterior hxQ hxi),
      hFg x hxQ _ fun i => by simp,
      ← dirichletSolution_eq_of_not_mem (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u) hxi]
    exact hbd x hx hxi
  · -- the energy
    rw [div_le_iff₀ hNpos]
    calc ∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
          ∑ i, v.grad i y ^ 2 ≤ ((3 : ℝ) ^ m) ^ d * (cv * M) ^ 2 :=
          setIntegral_sum_sq_grad_le hr2 (mul_nonneg hcv0 hM0) v hvreg'
      _ = cv ^ 2 * M ^ 2 * ((3 : ℝ) ^ m) ^ d := by ring
      _ ≤ Cf * M ^ 2 * ((3 : ℝ) ^ m) ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfv (sq_nonneg _))
            hNpos.le
  · -- the error
    have hsubC : crossingClusterVertices ω ⟨m, 0⟩ ⊆
        (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices := fun x hx =>
      ((⟨m, 0⟩ : TriadicCube d).mem_toIntegerCube_vertices x).mpr
        ((⟨m, 0⟩ : TriadicCube d).crossingCluster_subset ω (mem_crossingClusterVertices.mp hx))
    refine (error_combine hsubC u _ uc hM0 hcc0 herr hS').trans ?_
    rw [← hCe]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfe (by positivity)) hM0

end Rigidity.Dirichlet
