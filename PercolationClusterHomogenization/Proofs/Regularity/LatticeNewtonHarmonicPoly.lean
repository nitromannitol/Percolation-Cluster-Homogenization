import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonInterpolation

/-!
# Filtration by lattice harmonic Newton polynomials

Globally harmonic centered Newton sums, restricted to the lattice component, form an increasing
family of additive subgroups. Their centered differences recover the coefficients, and degree zero
consists exactly of the constants.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation

variable {d k : ℕ}

theorem latticeNewtonSum_add (k : ℕ) (c c' : (Fin d →₀ ℕ) → ℝ) :
    latticeNewtonSum k (c + c') = latticeNewtonSum k c + latticeNewtonSum k c' := by
  funext x
  simp only [latticeNewtonSum, Pi.add_apply, add_mul, sum_add_distrib]

@[simp] theorem latticeNewtonSum_neg (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ) :
    latticeNewtonSum k (-c) = - latticeNewtonSum k c := by
  funext x
  simp only [latticeNewtonSum, Pi.neg_apply, neg_mul, sum_neg_distrib]

/-- Subtraction of Newton sums subtracts their coefficient functions. -/
theorem latticeNewtonSum_sub (k : ℕ) (c c' : (Fin d →₀ ℕ) → ℝ) :
    latticeNewtonSum k (c - c') = latticeNewtonSum k c - latticeNewtonSum k c' := by
  rw [sub_eq_add_neg, latticeNewtonSum_add, latticeNewtonSum_neg, sub_eq_add_neg]

@[simp] theorem latticeNewtonSum_zero (d k : ℕ) :
    latticeNewtonSum k (0 : (Fin d →₀ ℕ) → ℝ) = 0 := by
  funext x
  simp [latticeNewtonSum]

/-- Extend a finite Newton coefficient array to a larger degree by adding zero coefficients. -/
theorem latticeNewtonSum_extend {k l : ℕ} (hkl : k ≤ l) (c : (Fin d →₀ ℕ) → ℝ) :
    latticeNewtonSum l (fun a => if a ∈ latticePolynomialIndices d k then c a else 0) =
      latticeNewtonSum k c := by
  classical
  funext x
  simp only [latticeNewtonSum]
  have hsub : latticePolynomialIndices d k ⊆ latticePolynomialIndices d l := fun a ha =>
    mem_latticePolynomialIndices.2 ((mem_latticePolynomialIndices.1 ha).trans hkl)
  symm
  calc
    _ = ∑ a ∈ latticePolynomialIndices d k,
        (if a ∈ latticePolynomialIndices d k then c a else 0) * latticeBinomial a x := by
      apply sum_congr rfl
      intro a ha
      rw [if_pos ha]
    _ = _ := sum_subset hsub fun a _ ha => by rw [if_neg ha, zero_mul]


/-- A centered difference at the origin recovers the corresponding Newton coefficient. -/
theorem centeredLatticeDifference_latticeNewtonSum (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) (b : Fin d →₀ ℕ)
    (hb : b.sum (fun _ n => n) ≤ k) :
    centeredLatticeDifference b (latticeNewtonSum k c) 0 = c b := by
  classical
  let L : ((Fin d → ℤ) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => centeredLatticeDifference b f 0
      map_add' := fun f g => centeredLatticeDifference_add b f g 0
      map_smul' := fun r f => by
        have hr : r • f = fun y => r * f y := by
          funext y
          simp only [Pi.smul_apply, smul_eq_mul]
        rw [hr]
        simpa only [RingHom.id_apply, smul_eq_mul] using
          centeredLatticeDifference_const_mul b r f 0 }
  have he : latticeNewtonSum k c =
      ∑ a ∈ latticePolynomialIndices d k, fun x => c a * latticeBinomial a x := by
    funext x
    simp only [latticeNewtonSum, Finset.sum_apply]
  change L (latticeNewtonSum k c) = c b
  rw [he, map_sum]
  have hterm (a : Fin d →₀ ℕ) :
      L (fun x => c a * latticeBinomial a x) = c a * (if b = a then 1 else 0) := by
    change centeredLatticeDifference b (fun x => c a * latticeBinomial a x) 0 = _
    rw [centeredLatticeDifference_const_mul]
    change c a * centeredLatticeDifference b
      (fun x => ∏ i, (centeredBinomial (a i)).eval (x i : ℝ)) 0 = _
    rw [centeredLatticeDifference_binomial_zero]
  simp_rw [hterm]
  rw [sum_eq_single b]
  · simp
  · intro a _ hab
    simp [Ne.symm hab]
  · intro h
    exact (h (mem_latticePolynomialIndices.mpr hb)).elim

/-- Restrictions to the lattice component of lattice harmonic Newton polynomials
of total degree at most `k`. -/
noncomputable def latticeNewtonHarmonicPoly (d k : ℕ) : AddSubgroup (latticeComponent d → ℝ) where
  carrier := {v | ∃ c : (Fin d →₀ ℕ) → ℝ, (∀ x, v x = latticeNewtonSum k c x.val) ∧
    ∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0}
  zero_mem' := ⟨0, by simp, by simp [latticeLaplacian]⟩
  add_mem' := by
    rintro v w ⟨c, hv, hcv⟩ ⟨c', hw, hcw⟩
    refine ⟨c + c', ?_, ?_⟩
    · intro x
      rw [latticeNewtonSum_add]
      simp only [Pi.add_apply, hv x, hw x]
    · intro x
      rw [latticeNewtonSum_add]
      change latticeLaplacian (fun y => latticeNewtonSum k c y + latticeNewtonSum k c' y) x = 0
      rw [latticeLaplacian_add, hcv x, hcw x, add_zero]
  neg_mem' := by
    rintro v ⟨c, hvc, hc⟩
    refine ⟨-c, ?_, ?_⟩
    · intro x
      rw [latticeNewtonSum_neg]
      simp only [Pi.neg_apply, hvc x]
    · intro x
      rw [latticeNewtonSum_neg]
      change latticeLaplacian (fun y => -latticeNewtonSum k c y) x = 0
      rw [latticeLaplacian_neg, hc x, neg_zero]


/-- The difference of represented harmonic polynomials is represented by coefficient subtraction. -/
theorem latticeNewtonHarmonicPoly_sub_coefficients
    {v w : latticeComponent d → ℝ} (c c' : (Fin d →₀ ℕ) → ℝ)
    (hv : ∀ x, v x = latticeNewtonSum k c x.val)
    (hw : ∀ x, w x = latticeNewtonSum k c' x.val)
    (hc : ∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0)
    (hc' : ∀ x, latticeLaplacian (latticeNewtonSum k c') x = 0) :
    (∀ x, (v - w) x = latticeNewtonSum k (c - c') x.val) ∧
      ∀ x, latticeLaplacian (latticeNewtonSum k (c - c')) x = 0 := by
  constructor
  · intro x
    rw [latticeNewtonSum_sub]
    simp only [Pi.sub_apply, hv x, hw x]
  · intro x
    rw [latticeNewtonSum_sub]
    change latticeLaplacian (fun y => latticeNewtonSum k c y - latticeNewtonSum k c' y) x = 0
    rw [latticeLaplacian_sub, hc x, hc' x, sub_self]

theorem latticeNewtonHarmonicPoly_mono (d : ℕ) :
    Monotone (latticeNewtonHarmonicPoly d) := by
  rintro k l hkl v ⟨c, hvc, hc⟩
  exact ⟨_, fun x => by rw [latticeNewtonSum_extend hkl]; exact hvc x,
    fun x => by rw [latticeNewtonSum_extend hkl]; exact hc x⟩

/-- A globally harmonic Newton polynomial is harmonic on every lattice ball. -/
theorem mem_latticeHarmonicClass_of_mem_latticeNewtonHarmonicPoly [NeZero d]
    {v : latticeComponent d → ℝ} (hv : v ∈ latticeNewtonHarmonicPoly d k)
    (z : Vertex d) (R : ℝ) : v ∈ latticeHarmonicClass z R := by
  obtain ⟨c, hvc, hc⟩ := hv
  exact ⟨latticeNewtonSum k c, hvc, fun x _ => hc x⟩

private theorem latticePolynomialIndices_zero (d : ℕ) :
    latticePolynomialIndices d 0 = {0} := by
  classical
  ext a
  rw [mem_latticePolynomialIndices, mem_singleton, Nat.le_zero]
  constructor
  · intro ha
    rw [Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)] at ha
    ext i
    have hi := single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
    simpa only [Finsupp.zero_apply] using Nat.le_zero.mp (hi.trans_eq ha)
  · rintro rfl
    simp

@[simp] theorem latticeNewtonSum_degree_zero (c : (Fin d →₀ ℕ) → ℝ) :
    latticeNewtonSum 0 c = fun _ => c 0 := by
  funext x
  simp only [latticeNewtonSum, latticePolynomialIndices_zero, sum_singleton]
  have h : latticeBinomial 0 x = 1 := by simp [latticeBinomial]
  rw [h, mul_one]

theorem latticeNewtonHarmonicPoly_degree_zero (d : ℕ) :
    latticeNewtonHarmonicPoly d 0 = clusterConstants (latticeComponent d) := by
  ext v
  constructor
  · rintro ⟨c, h, -⟩
    exact ⟨c 0, fun x => by simpa only [latticeNewtonSum_degree_zero] using h x⟩
  · rintro ⟨b, hb⟩
    refine ⟨fun _ => b, fun x => ?_, fun x => ?_⟩
    · simpa only [latticeNewtonSum_degree_zero] using hb x
    · simp [latticeLaplacian]; ring

end Rigidity.Proofs.Regularity
