import PercolationClusterHomogenization.Proofs.Cluster.UnshiftedCenteredFiniteMeyersPartition

/-!
# A local family for the centered finite Meyers tests

A cube is good when it has scale at least four and every grandchild passes the
unshifted centered test. The determining regions fit in its centered triple.
-/

namespace Rigidity.Proofs.Cluster

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External GeneralDim
open scoped Classical ENNReal

variable {d : ℕ}

/-- A cube passes the joint test if all of its grandchildren pass the unshifted test. -/
def jointCenteredFiniteMeyersGood (ε K : ℝ) (ω : Configuration d) : Set (TriadicCube d) :=
  {T | 4 ≤ T.scale ∧ ∀ a b : Fin d → Fin 3,
    (T.child a).child b ∈ unshiftedCenteredFiniteMeyersGood ε K ω}

/-- The determining region of a sufficiently small subcube fits inside the centered triple. -/
theorem translated_centeredTriple_subset_of_vertices_subset {B T : TriadicCube d}
    (hBT : B.vertices ⊆ T.vertices) (hs : B.scale + 2 ≤ T.scale) :
    (fun x : Vertex d => x + center B.scale B.center) ''
      (⟨B.scale + 1, 0⟩ : TriadicCube d).centeredTriple ⊆ T.centeredTriple := by
  have hcenter : center B.scale B.center = B.center := by
    have h := congrArg TriadicCube.center (triadicCube_eq_idx_center' B)
    exact h.symm
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  intro i
  have hc := hBT B.center_mem i
  change |2 * (B.center i - T.center i)| < T.side at hc
  have hyi := hy i
  change |2 * (y i - ((⟨B.scale + 1, 0⟩ : TriadicCube d).center i))| <
    3 * (⟨B.scale + 1, 0⟩ : TriadicCube d).side at hyi
  simp only [TriadicCube.center, TriadicCube.side, Pi.zero_apply, mul_zero, sub_zero,
    pow_succ] at hyi
  have hp : T.side = 3 ^ B.scale * 3 ^ (T.scale - B.scale) := by
    change (3 : ℤ) ^ T.scale = _
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have h9 : (9 : ℤ) ≤ 3 ^ (T.scale - B.scale) := by
    calc (9 : ℤ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (T.scale - B.scale) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (0 : ℤ) < 3 ^ B.scale := by positivity
  change |2 * ((y + center B.scale B.center) i - T.center i)| < 3 * T.side
  rw [hcenter, Pi.add_apply]
  have ha := abs_lt.mp hc
  have hy' := abs_lt.mp hyi
  apply abs_lt.mpr
  rw [hp] at ha ⊢
  constructor <;> nlinarith

/-- Joint goodness is determined by the edges in the centered triple. -/
theorem measurableSet_jointCenteredFiniteMeyersGood_local (hd : 0 < d) (ε K : ℝ)
    (T : TriadicCube d) :
    MeasurableSet[localEdgeSigma T.centeredTriple]
      {ω : Configuration d | T ∈ jointCenteredFiniteMeyersGood ε K ω} := by
  by_cases hT : 4 ≤ T.scale
  · have heq : {ω : Configuration d | T ∈ jointCenteredFiniteMeyersGood ε K ω} =
        ⋂ a : Fin d → Fin 3, ⋂ b : Fin d → Fin 3,
          {ω | (T.child a).child b ∈ unshiftedCenteredFiniteMeyersGood ε K ω} := by
      ext ω
      simp [jointCenteredFiniteMeyersGood, hT]
    rw [heq]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    have hsub : ((T.child a).child b).vertices ⊆ T.vertices :=
      ((T.child a).vertices_child_subset b (by simp [TriadicCube.child]; omega)).trans
        (T.vertices_child_subset a (by omega))
    apply localEdgeSigma_mono (translated_centeredTriple_subset_of_vertices_subset hsub ?_) _
      (measurableSet_unshiftedCenteredFiniteMeyersGood_local hd ε K _)
    simp only [TriadicCube.child]
    omega
  · have heq : {ω : Configuration d | T ∈ jointCenteredFiniteMeyersGood ε K ω} = ∅ := by
      ext ω
      simp [jointCenteredFiniteMeyersGood, hT]
    rw [heq]
    exact @MeasurableSet.empty _ (localEdgeSigma T.centeredTriple)

/-- Joint goodness is measurable in the configuration sigma-algebra. -/
theorem measurableSet_jointCenteredFiniteMeyersGood (hd : 0 < d) (ε K : ℝ)
    (T : TriadicCube d) :
    MeasurableSet {ω : Configuration d | T ∈ jointCenteredFiniteMeyersGood ε K ω} :=
  localEdgeSigma_le _ _ (measurableSet_jointCenteredFiniteMeyersGood_local hd ε K T)

/-- A failure bound for the unshifted test gives a failure bound for the joint test,
with the same test parameters. -/
theorem jointCenteredFiniteMeyersGood_failure_bound [NeZero d] {p : unitInterval}
    (ε K C c s : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hs1 : s ≤ 1)
    (htail : ∀ B : TriadicCube d,
      latticeBondLaw d p {ω | B ∉ unshiftedCenteredFiniteMeyersGood ε K ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ B.scale) ^ s))) :
    ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∀ T : TriadicCube d,
      latticeBondLaw d p {ω | T ∉ jointCenteredFiniteMeyersGood ε K ω} ≤
        ENNReal.ofReal (C' * Real.exp (-c' * ((3 : ℝ) ^ T.scale) ^ s)) := by
  let N : ℝ := Fintype.card (Fin d → Fin 3)
  have hN : 0 ≤ N := by positivity
  refine ⟨N * N * C + Real.exp ((c / 9) * 27), c / 9,
    add_nonneg (mul_nonneg (mul_nonneg hN hN) hC) (Real.exp_pos _).le,
    by positivity, fun T => ?_⟩
  by_cases hT : 4 ≤ T.scale
  · have hscale : ((3 : ℝ) ^ T.scale) ^ s ≤ 9 * ((3 : ℝ) ^ (T.scale - 2)) ^ s := by
      have heq : T.scale = (T.scale - 2) + 2 := by omega
      have h9 : (9 : ℝ) ^ s ≤ 9 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 9 by norm_num) hs1
      conv_lhs => rw [heq, pow_add, show (3 : ℝ) ^ 2 = 9 by norm_num,
        Real.mul_rpow (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left h9
        (Real.rpow_nonneg (show (0 : ℝ) ≤ (3 : ℝ) ^ (T.scale - 2) by positivity) s)]
    have hbound (a b : Fin d → Fin 3) :
        latticeBondLaw d p {ω | (T.child a).child b ∉ unshiftedCenteredFiniteMeyersGood ε K ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c / 9) * ((3 : ℝ) ^ T.scale) ^ s)) := by
      apply (htail ((T.child a).child b)).trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      have hb : ((T.child a).child b).scale = T.scale - 2 := by
        simp only [TriadicCube.child]
        omega
      rw [hb]
      nlinarith
    have hevent : {ω : Configuration d | T ∉ jointCenteredFiniteMeyersGood ε K ω} ⊆
        ⋃ a : Fin d → Fin 3, ⋃ b : Fin d → Fin 3,
          {ω | (T.child a).child b ∉ unshiftedCenteredFiniteMeyersGood ε K ω} := by
      intro ω hω
      simpa [jointCenteredFiniteMeyersGood, hT] using hω
    calc
      latticeBondLaw d p {ω | T ∉ jointCenteredFiniteMeyersGood ε K ω} ≤
          ∑ a : Fin d → Fin 3, ∑ b : Fin d → Fin 3,
            latticeBondLaw d p {ω | (T.child a).child b ∉ unshiftedCenteredFiniteMeyersGood ε K ω} :=
        (measure_mono hevent).trans ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun a _ => measure_iUnion_fintype_le _ _))
      _ ≤ ∑ _a : Fin d → Fin 3, ∑ _b : Fin d → Fin 3,
          ENNReal.ofReal (C * Real.exp (-(c / 9) * ((3 : ℝ) ^ T.scale) ^ s)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hbound a b
      _ = ENNReal.ofReal (N * N * C * Real.exp (-(c / 9) * ((3 : ℝ) ^ T.scale) ^ s)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hN hN) hC),
          ENNReal.ofReal_mul (mul_nonneg hN hN), ENNReal.ofReal_mul hN,
          ENNReal.ofReal_mul hC]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, ENNReal.ofReal_natCast]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
  · have hpow : (3 : ℝ) ^ T.scale ≤ 27 := by
      calc
        (3 : ℝ) ^ T.scale ≤ (3 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 27 := by norm_num
    have hr : ((3 : ℝ) ^ T.scale) ^ s ≤ 27 := by
      calc
        ((3 : ℝ) ^ T.scale) ^ s ≤ (3 : ℝ) ^ T.scale := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ (by norm_num)) hs1
        _ ≤ 27 := hpow
    have hexp : 1 ≤ Real.exp ((c / 9) * 27) *
        Real.exp (-(c / 9) * ((3 : ℝ) ^ T.scale) ^ s) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hlarge : 1 ≤ (N * N * C + Real.exp ((c / 9) * 27)) *
        Real.exp (-(c / 9) * ((3 : ℝ) ^ T.scale) ^ s) := by
      nlinarith [mul_nonneg (mul_nonneg hN hN) hC,
        Real.exp_pos (-(c / 9) * ((3 : ℝ) ^ T.scale) ^ s)]
    calc
      latticeBondLaw d p {ω | T ∉ jointCenteredFiniteMeyersGood ε K ω} ≤ 1 := by
        simpa only [measure_univ] using
          (measure_mono (Set.subset_univ {ω | T ∉ jointCenteredFiniteMeyersGood ε K ω}) :
            latticeBondLaw d p {ω | T ∉ jointCenteredFiniteMeyersGood ε K ω} ≤
              latticeBondLaw d p Set.univ)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hlarge

/-- The joint test has a stretched-exponential failure bound at every scale. -/
theorem exists_jointCenteredFiniteMeyersGood_failure_bound [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∃ C c s : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      (∀ T : TriadicCube d,
        latticeBondLaw d p {ω | T ∉ unshiftedCenteredFiniteMeyersGood ε K ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s))) ∧
      ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∀ T : TriadicCube d,
        latticeBondLaw d p {ω | T ∉ jointCenteredFiniteMeyersGood ε K ω} ≤
          ENNReal.ofReal (C' * Real.exp (-c' * ((3 : ℝ) ^ T.scale) ^ s)) := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, htail⟩ :=
    exists_unshiftedCenteredFiniteMeyersGood_failure_bound hd hpc
  exact ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, htail,
    jointCenteredFiniteMeyersGood_failure_bound ε K C c s hC hc hs1 htail⟩

end Rigidity.Proofs.Cluster
