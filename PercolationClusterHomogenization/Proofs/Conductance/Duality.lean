import PercolationClusterHomogenization.Proofs.Conductance.Quantities

/-!
# A dual formula for the finite problems behind `μ` and `ν`

For a finite set `S`, a test set `T` and a linear functional `G` on functions on `S` vanishing at
zero energy, the maximum of `J(v) = −½ ⟨∇v, a∇v⟩_S + G v` over the functions harmonic for `−∇·a∇` at
the points of `S` in `T` equals `inf_l sup_r Φ(l, r)`, where
`Φ(l, r) = J(r) + Σ_{x ∈ S ∩ T} l(x) (−∇·a∇ r)(x)` and `l`, `r` range over rational functions on
`S` (`exists_isGreatest_eq_iInf_iSup`). The proof is strong duality: at a maximizer `v`, the
functional `G − ⟨∇·, a∇v⟩` vanishes on the harmonic functions, hence is a combination
`−Σ λ₀(x) (−∇·a∇)(x)` of the constraints; at multipliers `λ₀ + δ` the objective is at most
`J(v) + 2d Σ δ(x)²` (`sum_ite_mul_envOperatorAt_le`, Young's inequality on each edge), and
rational points approach `v` and `λ₀`. The formula has countable index sets, which gives the
measurability of `μ` and `ν`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

open scoped Classical in
/-- The constraint map `v ↦ (1_{x ∈ T} (−∇·a∇v)(x))_{x ∈ S}`. -/
noncomputable def constraintMap (a : Environment d lam) (S : Finset (Vertex d))
    (T : Set (Vertex d)) : FiniteClusterFun S →ₗ[ℝ] (↥S → ℝ) :=
  LinearMap.pi fun x => if x.1 ∈ T then envOperatorAt a S x else 0

/-- The kernel of the constraint map is the space of functions harmonic at the points of `S` in
`T`. -/
theorem ker_constraintMap (a : Environment d lam) (S : Finset (Vertex d)) (T : Set (Vertex d)) :
    LinearMap.ker (constraintMap a S T) =
      ⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (envOperatorAt a S x) := by
  classical
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_iInf, constraintMap, LinearMap.pi_apply,
    funext_iff, Pi.zero_apply]
  constructor
  · intro h x hx
    have hx' := h x
    rwa [if_pos hx] at hx'
  · intro h x
    split_ifs with hx
    · exact h x hx
    · rfl

open scoped Classical in
/-- Young's inequality on each edge:
`Σ_{x ∈ S ∩ T} δ(x) (−∇·a∇w)(x) ≤ ½ ⟨∇w, a∇w⟩_S + 2d Σ_x δ(x)²`. -/
theorem sum_ite_mul_envOperatorAt_le (a : Environment d lam) (S : Finset (Vertex d))
    (T : Set (Vertex d)) (δ : ↥S → ℝ) (w : FiniteClusterFun S) :
    ∑ x : ↥S, (if x.1 ∈ T then δ x else 0) * envOperatorAt a S x w ≤
      envForm a S w w / 2 + 2 * d * ∑ x : ↥S, δ x ^ 2 := by
  have hrow : ∀ x : ↥S, ∑ y : ↥S, edgeConductance a x.1 y.1 ≤ 2 * d := by
    intro x
    calc ∑ y : ↥S, edgeConductance a x.1 y.1
        ≤ ∑ y : ↥S, (if (nearestNeighborGraph d).Adj x.1 y.1 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs with h
          · exact (edgeConductance_mem_Icc a x.1 y.1).2
          · rw [edgeConductance_eq_zero_of_not_adj a h]
      _ = ((Finset.univ.filter fun y : ↥S => (nearestNeighborGraph d).Adj x.1 y.1).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * d := by exact_mod_cast card_filter_lattice_adj_le x.1
  have hpt : ∀ x y : ↥S,
      (if x.1 ∈ T then δ x else 0) * (edgeConductance a x.1 y.1 * (w x - w y)) ≤
        (w x - w y) * edgeConductance a x.1 y.1 * (w x - w y) / 4 +
          edgeConductance a x.1 y.1 * δ x ^ 2 := by
    intro x y
    have hc := edgeConductance_mem_Icc a x.1 y.1
    have he : (if x.1 ∈ T then δ x else 0) ^ 2 ≤ δ x ^ 2 := by
      split_ifs
      · exact le_rfl
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_nonneg _
    nlinarith [mul_nonneg hc.1 (sq_nonneg ((w x - w y) / 2 - (if x.1 ∈ T then δ x else 0))),
      mul_le_mul_of_nonneg_left he hc.1]
  have h1 : ∑ x : ↥S, (if x.1 ∈ T then δ x else 0) * envOperatorAt a S x w =
      ∑ x : ↥S, ∑ y : ↥S,
        (if x.1 ∈ T then δ x else 0) * (edgeConductance a x.1 y.1 * (w x - w y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [envOperatorAt_apply, Finset.mul_sum]
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
  have h3a : ∑ x : ↥S, ∑ y : ↥S, ((w x - w y) * edgeConductance a x.1 y.1 * (w x - w y) / 4 +
      edgeConductance a x.1 y.1 * δ x ^ 2) =
      ∑ x : ↥S, ∑ y : ↥S, (w x - w y) * edgeConductance a x.1 y.1 * (w x - w y) / 4 +
        ∑ x : ↥S, ∑ y : ↥S, edgeConductance a x.1 y.1 * δ x ^ 2 := by
    simp only [Finset.sum_add_distrib]
  have h3b : ∑ x : ↥S, ∑ y : ↥S, (w x - w y) * edgeConductance a x.1 y.1 * (w x - w y) / 4 =
      (∑ x : ↥S, ∑ y : ↥S, (w x - w y) * edgeConductance a x.1 y.1 * (w x - w y)) / 4 := by
    simp only [Finset.sum_div]
  have h3c : ∑ x : ↥S, ∑ y : ↥S, edgeConductance a x.1 y.1 * δ x ^ 2 =
      ∑ x : ↥S, δ x ^ 2 * ∑ y : ↥S, edgeConductance a x.1 y.1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h4 : ∑ x : ↥S, δ x ^ 2 * ∑ y : ↥S, edgeConductance a x.1 y.1 ≤
      ∑ x : ↥S, δ x ^ 2 * (2 * d) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have h5 : ∑ x : ↥S, δ x ^ 2 * (2 * d) = 2 * d * ∑ x : ↥S, δ x ^ 2 := by
    rw [← Finset.sum_mul]
    ring
  rw [envForm_apply]
  linarith

open scoped Classical in
/-- The objective `J(v) + Σ_{x ∈ S ∩ T} l(x) (−∇·a∇v)(x)` with real multipliers. -/
noncomputable def dualObjectiveReal (a : Environment d lam) (S : Finset (Vertex d))
    (T : Set (Vertex d)) (G : Module.Dual ℝ (FiniteClusterFun S)) (l : ↥S → ℝ)
    (v : FiniteClusterFun S) : ℝ :=
  -(envForm a S v v / 2) + G v + ∑ x : ↥S, (if x.1 ∈ T then l x else 0) * envOperatorAt a S x v

/-- The objective at rational multipliers `l` and a rational point `r`. -/
noncomputable def dualObjective (a : Environment d lam) (S : Finset (Vertex d))
    (T : Set (Vertex d)) (G : Module.Dual ℝ (FiniteClusterFun S)) (l r : ↥S → ℚ) : ℝ :=
  dualObjectiveReal a S T G (fun x => (l x : ℝ)) (fun x => (r x : ℝ))

/-- On harmonic functions the multipliers do not contribute. -/
theorem dualObjectiveReal_of_mem (a : Environment d lam) (S : Finset (Vertex d))
    (T : Set (Vertex d)) (G : Module.Dual ℝ (FiniteClusterFun S)) (l : ↥S → ℝ)
    {v : FiniteClusterFun S}
    (hv : v ∈ ⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (envOperatorAt a S x)) :
    dualObjectiveReal a S T G l v = -(envForm a S v v / 2) + G v := by
  classical
  have h : ∀ x : ↥S, x.1 ∈ T → envOperatorAt a S x v = 0 := by
    intro x hx
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
    exact hv x hx
  unfold dualObjectiveReal
  rw [Finset.sum_eq_zero fun x _ => ?_, add_zero]
  split_ifs with hx
  · rw [h x hx, mul_zero]
  · rw [zero_mul]

/-- The objective with real multipliers is continuous in `v`. -/
theorem continuous_dualObjectiveReal (a : Environment d lam) (S : Finset (Vertex d))
    (T : Set (Vertex d)) (G : Module.Dual ℝ (FiniteClusterFun S)) (l : ↥S → ℝ) :
    Continuous (dualObjectiveReal a S T G l) := by
  classical
  have hB : Continuous fun v : FiniteClusterFun S => envForm a S v v := by
    simp only [envForm_apply]
    fun_prop
  have hO : ∀ x : ↥S, Continuous fun v : FiniteClusterFun S => envOperatorAt a S x v := by
    intro x
    simp only [envOperatorAt_apply]
    fun_prop
  have hG : Continuous fun v : FiniteClusterFun S => G v := G.continuous_of_finiteDimensional
  unfold dualObjectiveReal
  exact ((hB.div_const 2).neg.add hG).add
    (continuous_finsetSum _ fun x _ => continuous_const.mul (hO x))

/-- **Strong duality with a quadratic margin.** If `G` vanishes at zero energy, the maximum of
`J` over the harmonic functions is attained at some `v`, and there are multipliers `λ₀` with
`J(w) + Σ_{x ∈ S ∩ T} (λ₀ + δ)(x) (−∇·a∇w)(x) ≤ J(v) + 2d Σ δ(x)²` for all `δ` and `w`. -/
theorem exists_dual_bound (a : Environment d lam) (S : Finset (Vertex d)) (T : Set (Vertex d))
    (G : Module.Dual ℝ (FiniteClusterFun S)) (hG : ∀ u, envForm a S u u = 0 → G u = 0) :
    ∃ v ∈ (⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (envOperatorAt a S x)),
      (∀ w ∈ (⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (envOperatorAt a S x)),
        -(envForm a S w w / 2) + G w ≤ -(envForm a S v v / 2) + G v) ∧
      ∃ l₀ : ↥S → ℝ, ∀ (δ : ↥S → ℝ) (w : FiniteClusterFun S),
        dualObjectiveReal a S T G (l₀ + δ) w ≤
          -(envForm a S v v / 2) + G v + 2 * d * ∑ x : ↥S, δ x ^ 2 := by
  classical
  set A := ⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (envOperatorAt a S x) with hA
  obtain ⟨v, hv, hmin⟩ := exists_envForm_minimizer a A G hG
  have hvar : ∀ w ∈ A, envForm a S w v = G w := fun w hw => (hmin w hw).1
  have hmax : ∀ w ∈ A, -(envForm a S w w / 2) + G w ≤ -(envForm a S v v / 2) + G v :=
    fun w hw => by linarith [(hmin w hw).2]
  have hφ : (G - LinearMap.flip (envForm a S) v) ∈
      (LinearMap.ker (constraintMap a S T)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [ker_constraintMap] at hw
    rw [LinearMap.sub_apply, LinearMap.flip_apply, hvar w hw, sub_self]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨m, hm⟩ := hφ
  have hmw : ∀ w, m (constraintMap a S T w) = G w - envForm a S w v := by
    intro w
    have h := LinearMap.congr_fun hm w
    rw [LinearMap.dualMap_apply, LinearMap.sub_apply, LinearMap.flip_apply] at h
    exact h
  set mx : ↥S → ℝ := fun x => m fun j => if x = j then 1 else 0 with hmx
  have hsum : ∀ w, m (constraintMap a S T w) =
      ∑ x : ↥S, (if x.1 ∈ T then mx x else 0) * envOperatorAt a S x w := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ m]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [constraintMap, LinearMap.pi_apply, smul_eq_mul]
    split_ifs with hx
    · ring
    · simp
  have hvv : envForm a S v v = G v := hvar v hv
  have hop : ∀ x : ↥S, x.1 ∈ T → envOperatorAt a S x v = 0 := by
    intro x hx
    have hv' := hv
    simp only [hA, Submodule.mem_iInf, LinearMap.mem_ker] at hv'
    exact hv' x hx
  refine ⟨v, hv, hmax, fun x => -mx x, fun δ w => ?_⟩
  have hsplit : dualObjectiveReal a S T G ((fun x => -mx x) + δ) w =
      -(envForm a S w w / 2) + envForm a S w v +
        ∑ x : ↥S, (if x.1 ∈ T then δ x else 0) * envOperatorAt a S x w := by
    unfold dualObjectiveReal
    have hterm : ∀ x : ↥S,
        (if x.1 ∈ T then ((fun x => -mx x) + δ) x else 0) * envOperatorAt a S x w =
          -((if x.1 ∈ T then mx x else 0) * envOperatorAt a S x w) +
            (if x.1 ∈ T then δ x else 0) * envOperatorAt a S x w := by
      intro x
      simp only [Pi.add_apply]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← hsum, hmw]
    ring
  have hwv : ∑ x : ↥S, (if x.1 ∈ T then δ x else 0) * envOperatorAt a S x w =
      ∑ x : ↥S, (if x.1 ∈ T then δ x else 0) * envOperatorAt a S x (w - v) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sub]
    split_ifs with hx
    · rw [hop x hx, sub_zero]
    · rw [zero_mul, zero_mul]
  have hyoung := sum_ite_mul_envOperatorAt_le a S T δ (w - v)
  have hquad : envForm a S (w - v) (w - v) =
      envForm a S w w - 2 * envForm a S w v + envForm a S v v := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [envForm_symm a S v w]
    ring
  rw [hsplit, hwv]
  linarith

/-- **The dual formula.** If `G` vanishes at zero energy, the maximum of
`J(v) = −½ ⟨∇v, a∇v⟩_S + G v` over the functions harmonic at the points of `S` in `T` is attained,
and its value is `inf_l sup_r Φ(l, r)` over rational `l` and `r`. -/
theorem exists_isGreatest_eq_iInf_iSup (a : Environment d lam) (S : Finset (Vertex d))
    (T : Set (Vertex d)) (G : Module.Dual ℝ (FiniteClusterFun S))
    (hG : ∀ u, envForm a S u u = 0 → G u = 0) :
    ∃ v ∈ (⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (envOperatorAt a S x)),
      (∀ w ∈ (⨅ (x : ↥S) (_ : x.1 ∈ T), LinearMap.ker (envOperatorAt a S x)),
        -(envForm a S w w / 2) + G w ≤ -(envForm a S v v / 2) + G v) ∧
      -(envForm a S v v / 2) + G v = ⨅ l : ↥S → ℚ, ⨆ r : ↥S → ℚ, dualObjective a S T G l r := by
  obtain ⟨v, hv, hmax, l₀, hbound⟩ := exists_dual_bound a S T G hG
  refine ⟨v, hv, hmax, ?_⟩
  set J := -(envForm a S v v / 2) + G v with hJ
  have hle : ∀ l r : ↥S → ℚ, dualObjective a S T G l r ≤
      J + 2 * d * ∑ x : ↥S, ((l x : ℝ) - l₀ x) ^ 2 := by
    intro l r
    have h := hbound (fun x => (l x : ℝ) - l₀ x) (fun x => (r x : ℝ))
    have hl : l₀ + (fun x => (l x : ℝ) - l₀ x) = fun x => (l x : ℝ) := by
      funext x
      simp
    rw [hl] at h
    exact h
  have hbdd : ∀ l : ↥S → ℚ, BddAbove (Set.range fun r => dualObjective a S T G l r) :=
    fun l => ⟨_, by rintro _ ⟨r, rfl⟩; exact hle l r⟩
  have hlow : ∀ l : ↥S → ℚ, J ≤ ⨆ r : ↥S → ℚ, dualObjective a S T G l r := by
    intro l
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc := (continuous_dualObjectiveReal a S T G (fun x => (l x : ℝ))).continuousAt (x := v)
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨η, hη, hηc⟩ := hc ε hε
    have hrat : ∀ x : ↥S, ∃ q : ℚ, dist (q : ℝ) (v x) < η := by
      intro x
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v x - η < v x + η by linarith)
      refine ⟨q, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    choose r hr using hrat
    have hdist : dist (fun x => (r x : ℝ)) v < η := (dist_pi_lt_iff hη).2 hr
    have h := hηc hdist
    rw [Real.dist_eq, abs_lt] at h
    have hval : dualObjectiveReal a S T G (fun x => (l x : ℝ)) v = J :=
      dualObjectiveReal_of_mem a S T G _ hv
    have hsup : dualObjectiveReal a S T G (fun x => (l x : ℝ)) (fun x => (r x : ℝ)) ≤
        ⨆ r : ↥S → ℚ, dualObjective a S T G l r :=
      le_ciSup (hbdd l) r
    linarith [h.1]
  have hupper : ∀ ε > 0, ∃ l : ↥S → ℚ, ⨆ r : ↥S → ℚ, dualObjective a S T G l r ≤ J + ε := by
    intro ε hε
    set K : ℝ := 2 * d * (Fintype.card ↥S) + 1 with hK
    have hK0 : 0 < K := by positivity
    set η := Real.sqrt (ε / K) with hηdef
    have hη : 0 < η := Real.sqrt_pos.2 (div_pos hε hK0)
    have hrat : ∀ x : ↥S, ∃ q : ℚ, |(q : ℝ) - l₀ x| < η := by
      intro x
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l₀ x - η < l₀ x + η by linarith)
      refine ⟨q, ?_⟩
      rw [abs_lt]
      constructor <;> linarith
    choose l hl using hrat
    refine ⟨l, ciSup_le fun r => (hle l r).trans ?_⟩
    have hsq : ∀ x : ↥S, ((l x : ℝ) - l₀ x) ^ 2 ≤ ε / K := by
      intro x
      have h := hl x
      have h2 : ((l x : ℝ) - l₀ x) ^ 2 < η ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
      rw [hηdef, Real.sq_sqrt (div_pos hε hK0).le] at h2
      exact h2.le
    have hS : ∑ x : ↥S, ((l x : ℝ) - l₀ x) ^ 2 ≤ (Fintype.card ↥S) * (ε / K) := by
      calc ∑ x : ↥S, ((l x : ℝ) - l₀ x) ^ 2 ≤ ∑ _x : ↥S, ε / K := Finset.sum_le_sum fun x _ => hsq x
        _ = (Fintype.card ↥S) * (ε / K) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hfin : 2 * d * ((Fintype.card ↥S) * (ε / K)) ≤ ε := by
      rw [show 2 * (d : ℝ) * ((Fintype.card ↥S) * (ε / K)) =
        ε * ((2 * d * (Fintype.card ↥S)) / K) by ring]
      have h1 : (2 * (d : ℝ) * (Fintype.card ↥S)) / K ≤ 1 := by
        rw [div_le_one hK0, hK]
        linarith
      nlinarith
    have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hS hd0]
  have hbddB : BddBelow (Set.range fun l : ↥S → ℚ => ⨆ r : ↥S → ℚ, dualObjective a S T G l r) :=
    ⟨J, by rintro _ ⟨l, rfl⟩; exact hlow l⟩
  apply le_antisymm
  · exact le_ciInf hlow
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨l, hl⟩ := hupper ε hε
    exact (ciInf_le hbddB l).trans hl

/-- The dual formula depends only on the values of the functions: on equal carriers with the same
test points and functionals with the same values, it gives the same number. -/
theorem iInf_iSup_dualObjective_congr (a : Environment d lam) {S₁ S₂ : Finset (Vertex d)}
    (h : S₁ = S₂) {T₁ T₂ : Set (Vertex d)} (hT : ∀ x ∈ S₁, x ∈ T₁ ↔ x ∈ T₂)
    (G₁ : Module.Dual ℝ (FiniteClusterFun S₁)) (G₂ : Module.Dual ℝ (FiniteClusterFun S₂))
    (hG : ∀ (u₁ : FiniteClusterFun S₁) (u₂ : FiniteClusterFun S₂),
      (∀ x (h₁ : x ∈ S₁) (h₂ : x ∈ S₂), u₁ ⟨x, h₁⟩ = u₂ ⟨x, h₂⟩) → G₁ u₁ = G₂ u₂) :
    (⨅ l : ↥S₁ → ℚ, ⨆ r : ↥S₁ → ℚ, dualObjective a S₁ T₁ G₁ l r) =
      ⨅ l : ↥S₂ → ℚ, ⨆ r : ↥S₂ → ℚ, dualObjective a S₂ T₂ G₂ l r := by
  classical
  subst h
  have hG' : G₁ = G₂ := LinearMap.ext fun u => hG u u fun _ _ _ => rfl
  subst hG'
  congr 1
  funext l
  congr 1
  funext r
  unfold dualObjective dualObjectiveReal
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x.1 ∈ T₁
  · rw [if_pos hx, if_pos ((hT x.1 x.2).1 hx)]
  · rw [if_neg hx, if_neg fun h => hx ((hT x.1 x.2).2 h)]

end Rigidity.Conductance
