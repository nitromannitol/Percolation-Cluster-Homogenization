import Mathlib
import LatticeProb.Prob.Percolation.LatticeBondModel

/-!
# Mollification of a finite lattice datum

A finite lattice datum is extended by constants on half-open unit cells and
convolved with a smooth, compactly supported kernel.
-/

open MeasureTheory Set
open scoped Convolution ContDiff

namespace Rigidity.Continuum

open LatticeProb.Percolation

variable {d : ℕ}

/-- The half-open unit cell centred at a lattice point. -/
def unitCell (z : Vertex d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, (z i : ℝ) - 1 / 2 < x i ∧ x i ≤ (z i : ℝ) + 1 / 2}

/-- The centred continuum cube associated with the triadic scale. -/
def closedCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i| ≤ (((3 : ℝ) ^ m - 1) / 2)}

/-- The finite step extension using the half-open unit cells. -/
noncomputable def cellExtension (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ z ∈ D, (unitCell z).indicator (fun _ => f z) x

/-- Convolution of the finite step extension with a continuum kernel. -/
noncomputable def cellMollification (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, cellExtension D f x * ρ (y - x)

/-- Each half-open unit cell is measurable. -/
theorem measurableSet_unitCell (z : Vertex d) : MeasurableSet (unitCell z) := by
  have h : unitCell z = (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹'
      Set.pi Set.univ (fun i => Set.Ioc ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)) := by
    ext x
    simp [unitCell, Set.mem_pi]
  rw [h]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

/-- Each half-open unit cell has volume one. -/
theorem volume_unitCell (z : Vertex d) : volume (unitCell z) = 1 := by
  have h : unitCell z = (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹'
      Set.pi Set.univ (fun i => Set.Ioc ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)) := by
    ext x
    simp [unitCell, Set.mem_pi]
  rw [h, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioc]
  have e : ∀ i : Fin d, (z i : ℝ) + 1 / 2 - ((z i : ℝ) - 1 / 2) = 1 := fun i => by ring
  simp only [e, ENNReal.ofReal_one, Finset.prod_const_one]

/-- The finite step extension is integrable on Euclidean space. -/
theorem integrable_cellExtension (D : Finset (Vertex d)) (f : Vertex d → ℝ) :
    Integrable (cellExtension D f) := by
  classical
  unfold cellExtension
  apply integrable_finsetSum
  intro z hz
  rw [integrable_indicator_iff (measurableSet_unitCell z)]
  exact integrableOn_const (C := f z) (by rw [volume_unitCell z]; exact ENNReal.one_ne_top)

/-- Convolution with a compactly supported smooth kernel is smooth. -/
theorem contDiff_cellMollification (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) : ContDiff ℝ ∞ (cellMollification D f ρ) := by
  have heq : cellMollification D f ρ =
      cellExtension D f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := by
    funext y
    rfl
  rw [heq]
  exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_cellExtension D f).locallyIntegrable hρ

/-- The open coordinate box supporting the mollifying kernel. -/
def halfUnitBox : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i| < 1 / 2}

/-- The open half-unit box is measurable and has volume one. -/
theorem measurableSet_halfUnitBox : MeasurableSet (halfUnitBox (d := d)) := by
  have h : halfUnitBox (d := d) = (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹'
      Set.pi Set.univ (fun _ => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x
    simp only [halfUnitBox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Ioo, abs_lt]
  rw [h]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

/-- The open half-unit box has volume one. -/
theorem volume_halfUnitBox : volume (halfUnitBox (d := d)) = 1 := by
  have h : halfUnitBox (d := d) = (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹'
      Set.pi Set.univ (fun _ => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x
    simp only [halfUnitBox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Ioo, abs_lt]
  rw [h, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioo]
  norm_num

/-- A smooth probability kernel supported in the open half-unit box. -/
structure CellKernel (d : ℕ) where
  toFun : EuclideanSpace ℝ (Fin d) → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compactSupport : HasCompactSupport toFun
  nonneg : ∀ x, 0 ≤ toFun x
  tsupport_subset : tsupport toFun ⊆ halfUnitBox
  integral_one : ∫ x, toFun x = 1

/-- A point belongs to at most one half-open unit cell. -/
theorem unitCell_eq_of_mem {z w : Vertex d} {x : EuclideanSpace ℝ (Fin d)}
    (hz : x ∈ unitCell z) (hw : x ∈ unitCell w) : z = w := by
  funext i
  have hz' := hz i
  have hw' := hw i
  have hzw : z i - w i < 1 := by
    have h : ((z i - w i : ℤ) : ℝ) < 1 := by push_cast; linarith
    exact_mod_cast h
  have hwz : w i - z i < 1 := by
    have h : ((w i - z i : ℤ) : ℝ) < 1 := by push_cast; linarith
    exact_mod_cast h
  omega

/-- On an indexed cell the finite extension equals the lattice datum. -/
theorem cellExtension_eq_of_mem (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    {z : Vertex d} (hz : z ∈ D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCell z) : cellExtension D f x = f z := by
  classical
  unfold cellExtension
  rw [Finset.sum_eq_single z]
  · simp only [Set.indicator_of_mem hx]
  · intro w _ hw
    have hnot : x ∉ unitCell w := fun h => hw (unitCell_eq_of_mem h hx)
    simp only [Set.indicator_of_notMem hnot]
  · intro hnot
    exact (hnot hz).elim

/-- The derivative is the convolution of the finite extension with the
Fréchet derivative of the kernel. -/
theorem hasFDerivAt_cellMollification (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (cellMollification D f ρ)
      ((cellExtension D f ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR
        (EuclideanSpace ℝ (Fin d)), volume] fderiv ℝ ρ) y) y := by
  have heq : cellMollification D f ρ =
      cellExtension D f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := by
    funext y
    rfl
  rw [heq]
  exact hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_cellExtension D f).locallyIntegrable (hρ.of_le (by simp)) y

/-- A cell sampled by a half-unit kernel from a point in the closed
half-unit cell around `x` has centre within one lattice step of `x`. -/
theorem cellCentre_near {x z : Vertex d} {y t : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i, |y i - (x i : ℝ)| ≤ 1 / 2)
    (ht : t ∈ halfUnitBox) (hz : y - t ∈ unitCell z) :
    ∀ i, |(z i : ℝ) - (x i : ℝ)| ≤ 1 := by
  intro i
  have hy' := abs_le.mp (hy i)
  have ht' := abs_lt.mp (ht i)
  have hz' := hz i
  have hlow : (-2 : ℤ) < z i - x i := by
    have h : (-2 : ℝ) < ((z i - x i : ℤ) : ℝ) := by
      push_cast
      simp only [PiLp.sub_apply] at hz'
      linarith
    exact_mod_cast h
  have hhigh : z i - x i < (2 : ℤ) := by
    have h : ((z i - x i : ℤ) : ℝ) < 2 := by
      push_cast
      simp only [PiLp.sub_apply] at hz'
      linarith
    exact_mod_cast h
  have hzint : |z i - x i| ≤ (1 : ℤ) := by
    rw [abs_le]
    omega
  have hzr : |((z i - x i : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hzint
  simpa only [Int.cast_sub] using hzr

/-- Local donor bounds transfer to the finite extension wherever the kernel
samples it. The coverage premise says that every sampled point lies in a
cell indexed by the finite datum. -/
theorem abs_cellExtension_sub_le_of_donors (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    (ρ : CellKernel d) (x : Vertex d) (y : EuclideanSpace ℝ (Fin d)) {a K : ℝ}
    (hy : ∀ i, |y i - (x i : ℝ)| ≤ 1 / 2)
    (hcover : ∀ t ∈ Function.support ρ.toFun, ∃ z ∈ D, y - t ∈ unitCell z)
    (hdonor : ∀ z ∈ D, (∀ i, |(z i : ℝ) - (x i : ℝ)| ≤ 1) → |f z - a| ≤ K)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Function.support ρ.toFun) :
    |cellExtension D f (y - t) - a| ≤ K := by
  obtain ⟨z, hzD, hz⟩ := hcover t ht
  rw [cellExtension_eq_of_mem D f hzD hz]
  exact hdonor z hzD (cellCentre_near hy (ρ.tsupport_subset (subset_closure ht)) hz)

/-- The mollified value is within the local donor bound of the comparison
value whenever the kernel samples only cells in the finite datum. -/
theorem abs_cellMollification_sub_le_of_donors (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    (ρ : CellKernel d) (x : Vertex d) (y : EuclideanSpace ℝ (Fin d)) {a K : ℝ}
    (hy : ∀ i, |y i - (x i : ℝ)| ≤ 1 / 2)
    (hcover : ∀ t ∈ Function.support ρ.toFun, ∃ z ∈ D, y - t ∈ unitCell z)
    (hdonor : ∀ z ∈ D, (∀ i, |(z i : ℝ) - (x i : ℝ)| ≤ 1) → |f z - a| ≤ K) :
    |cellMollification D f ρ.toFun y - a| ≤ K := by
  have hiρ : Integrable ρ.toFun := ρ.smooth.continuous.integrable_of_hasCompactSupport ρ.compactSupport
  have hiρy : Integrable (fun z => ρ.toFun (y - z)) := hiρ.comp_sub_left y
  have hconv : Integrable (fun z => cellExtension D f z * ρ.toFun (y - z)) := by
    exact (ρ.compactSupport.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_cellExtension D f).locallyIntegrable ρ.smooth.continuous y).integrable
  have hmass : ∫ z, ρ.toFun (y - z) = 1 := by
    rw [integral_sub_left_eq_self]
    exact ρ.integral_one
  have heq : cellMollification D f ρ.toFun y - a =
      ∫ z, (cellExtension D f z - a) * ρ.toFun (y - z) := by
    have he : (fun z => (cellExtension D f z - a) * ρ.toFun (y - z)) =
        fun z => cellExtension D f z * ρ.toFun (y - z) - a * ρ.toFun (y - z) := by
      funext z
      ring
    rw [he, integral_sub hconv (hiρy.const_mul a), integral_const_mul, hmass]
    simp only [cellMollification, mul_one]
  rw [heq]
  have hbound : ∀ z, ‖(cellExtension D f z - a) * ρ.toFun (y - z)‖ ≤ K * ρ.toFun (y - z) := by
    intro z
    by_cases hz : ρ.toFun (y - z) = 0
    · simp [hz]
    · have hlocal := abs_cellExtension_sub_le_of_donors D f ρ x y hy hcover hdonor
        (show y - z ∈ Function.support ρ.toFun from hz)
      simp only [sub_sub_cancel] at hlocal
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.nonneg _)]
      exact mul_le_mul_of_nonneg_right hlocal (ρ.nonneg _)
  have hb := norm_integral_le_of_norm_le (hiρy.const_mul K) (Filter.Eventually.of_forall hbound)
  rw [integral_const_mul, hmass, mul_one] at hb
  simpa only [Real.norm_eq_abs] using hb

/-- A nonnegative differentiable kernel has zero derivative at each of
its zeroes. -/
theorem CellKernel.fderiv_eq_zero_of_eq_zero (ρ : CellKernel d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ρ.toFun x = 0) :
    fderiv ℝ ρ.toFun x = 0 := by
  have hmin : IsLocalMin ρ.toFun x := by
    filter_upwards with y
    simpa only [hx] using ρ.nonneg y
  exact hmin.fderiv_eq_zero

/-- The integral of the derivative of a smooth compactly supported
unit-mass kernel vanishes. -/
theorem CellKernel.integral_fderiv_eq_zero (ρ : CellKernel d) :
    (∫ x, fderiv ℝ ρ.toFun x) = 0 := by
  let X := EuclideanSpace ℝ (Fin d)
  let one : X → ℝ := fun _ => 1
  have hconst : one ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ.toFun =
      (fun _ : X => (1 : ℝ)) := by
    funext y
    change (∫ x, (1 : ℝ) * ρ.toFun (y - x)) = 1
    simp only [one_mul, integral_sub_left_eq_self, ρ.integral_one]
  have hd := ρ.compactSupport.hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (show LocallyIntegrable one volume from locallyIntegrable_const (1 : ℝ))
      (ρ.smooth.of_le (by simp)) (0 : X)
  rw [hconst] at hd
  have hz : ((one ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR X, volume]
      fderiv ℝ ρ.toFun) (0 : X)) = 0 := by
    rw [← hd.fderiv]
    exact fderiv_const_apply (1 : ℝ)
  change (∫ x : X, (1 : ℝ) • fderiv ℝ ρ.toFun (0 - x)) = 0 at hz
  simpa only [one_smul, zero_sub, integral_neg_eq_self] using hz

/-- The gradient of the kernel is integrable. -/
theorem CellKernel.integrable_fderiv (ρ : CellKernel d) :
    Integrable (fderiv ℝ ρ.toFun) :=
  (ρ.smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (ρ.compactSupport.fderiv ℝ)

/-- The gradient norms of the kernel have a finite upper bound. -/
theorem CellKernel.bddAbove_fderiv_norm (ρ : CellKernel d) :
    BddAbove (Set.range (fun x => ‖fderiv ℝ ρ.toFun x‖)) :=
  (ρ.smooth.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (ρ.compactSupport.fderiv ℝ).norm

/-- The global supremum of the kernel's Euclidean gradient norm. -/
noncomputable def CellKernel.gradientSup (ρ : CellKernel d) : ℝ :=
  ⨆ x, ‖fderiv ℝ ρ.toFun x‖

/-- The kernel gradient norm is bounded by its finite supremum. -/
theorem CellKernel.fderiv_norm_le_gradientSup (ρ : CellKernel d)
    (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ ρ.toFun x‖ ≤ ρ.gradientSup :=
  le_ciSup ρ.bddAbove_fderiv_norm x

/-- The global gradient supremum is nonnegative. -/
theorem CellKernel.gradientSup_nonneg (ρ : CellKernel d) : 0 ≤ ρ.gradientSup :=
  (norm_nonneg (fderiv ℝ ρ.toFun 0)).trans (ρ.fderiv_norm_le_gradientSup 0)

/-- Since the kernel is supported in a box of volume one, the integral
of its gradient norm is at most its global gradient supremum. -/
theorem CellKernel.integral_fderiv_norm_le (ρ : CellKernel d) :
    (∫ x, ‖fderiv ℝ ρ.toFun x‖) ≤ ρ.gradientSup := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := halfUnitBox
  have hI : Integrable (B.indicator (fun _ => ρ.gradientSup)) := by
    rw [integrable_indicator_iff measurableSet_halfUnitBox]
    exact integrableOn_const (C := ρ.gradientSup) (by rw [volume_halfUnitBox]; exact ENNReal.one_ne_top)
  have hpoint : ∀ x, ‖fderiv ℝ ρ.toFun x‖ ≤ B.indicator (fun _ => ρ.gradientSup) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact ρ.fderiv_norm_le_gradientSup x
    · have hρ : ρ.toFun x = 0 := by
        by_contra hne
        exact hx (ρ.tsupport_subset (subset_closure (show x ∈ Function.support ρ.toFun from hne)))
      rw [Set.indicator_of_notMem hx, ρ.fderiv_eq_zero_of_eq_zero hρ, norm_zero]
  have h := integral_mono ρ.integrable_fderiv.norm hI hpoint
  rw [integral_indicator_const _ measurableSet_halfUnitBox, Measure.real, volume_halfUnitBox] at h
  simpa only [ENNReal.toReal_one, one_smul] using h

/-- The derivative of the mollification is bounded by the local donor
bound times the global Euclidean operator norm of the kernel derivative. -/
theorem norm_fderiv_cellMollification_le_of_donors
    (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    (ρ : CellKernel d) (x : Vertex d) (y : EuclideanSpace ℝ (Fin d)) {a K : ℝ}
    (hK : 0 ≤ K) (hy : ∀ i, |y i - (x i : ℝ)| ≤ 1 / 2)
    (hcover : ∀ t ∈ Function.support ρ.toFun, ∃ z ∈ D, y - t ∈ unitCell z)
    (hdonor : ∀ z ∈ D, (∀ i, |(z i : ℝ) - (x i : ℝ)| ≤ 1) → |f z - a| ≤ K) :
    ‖fderiv ℝ (cellMollification D f ρ.toFun) y‖ ≤ ρ.gradientSup * K := by
  let X := EuclideanSpace ℝ (Fin d)
  have hg : Integrable (fun z : X => fderiv ℝ ρ.toFun (y - z)) :=
    ρ.integrable_fderiv.comp_sub_left y
  have hconv : Integrable (fun z : X => cellExtension D f z • fderiv ℝ ρ.toFun (y - z)) := by
    have h := ((ρ.compactSupport.fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℝ).precompR X)
      (integrable_cellExtension D f).locallyIntegrable
      (ρ.smooth.continuous_fderiv (by simp)) y).integrable
    exact h
  have hcancel : (∫ z : X, fderiv ℝ ρ.toFun (y - z)) = 0 := by
    rw [integral_sub_left_eq_self]
    exact ρ.integral_fderiv_eq_zero
  have hder := (hasFDerivAt_cellMollification D f ρ.smooth ρ.compactSupport y).fderiv
  change fderiv ℝ (cellMollification D f ρ.toFun) y =
    ∫ z : X, cellExtension D f z • fderiv ℝ ρ.toFun (y - z) at hder
  have heq : fderiv ℝ (cellMollification D f ρ.toFun) y =
      ∫ z : X, (cellExtension D f z - a) • fderiv ℝ ρ.toFun (y - z) := by
    rw [hder]
    have he : (fun z : X => (cellExtension D f z - a) • fderiv ℝ ρ.toFun (y - z)) =
        fun z => cellExtension D f z • fderiv ℝ ρ.toFun (y - z) -
          a • fderiv ℝ ρ.toFun (y - z) := by
      funext z
      exact sub_smul _ _ _
    rw [he, integral_sub hconv (hg.fun_smul a), integral_smul, hcancel, smul_zero, sub_zero]
  rw [heq]
  have hpoint : ∀ z : X, ‖(cellExtension D f z - a) • fderiv ℝ ρ.toFun (y - z)‖ ≤
      K * ‖fderiv ℝ ρ.toFun (y - z)‖ := by
    intro z
    by_cases hz : ρ.toFun (y - z) = 0
    · rw [ρ.fderiv_eq_zero_of_eq_zero hz]
      simp
    · have hlocal := abs_cellExtension_sub_le_of_donors D f ρ x y hy hcover hdonor
        (show y - z ∈ Function.support ρ.toFun from hz)
      simp only [sub_sub_cancel] at hlocal
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hlocal (norm_nonneg _)
  have hnorm : Integrable (fun z : X => ‖fderiv ℝ ρ.toFun (y - z)‖) :=
    ρ.integrable_fderiv.norm.comp_sub_left y
  calc
    _ ≤ ∫ z : X, K * ‖fderiv ℝ ρ.toFun (y - z)‖ :=
      norm_integral_le_of_norm_le (hnorm.const_mul K) (Filter.Eventually.of_forall hpoint)
    _ = K * ∫ z : X, ‖fderiv ℝ ρ.toFun z‖ := by
      rw [integral_const_mul]
      congr 1
      exact integral_sub_left_eq_self (fun z : X => ‖fderiv ℝ ρ.toFun z‖) volume y
    _ ≤ K * ρ.gradientSup := mul_le_mul_of_nonneg_left ρ.integral_fderiv_norm_le hK
    _ = ρ.gradientSup * K := mul_comm _ _

end Rigidity.Continuum
