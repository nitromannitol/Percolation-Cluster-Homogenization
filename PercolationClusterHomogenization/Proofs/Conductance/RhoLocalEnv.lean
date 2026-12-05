import PercolationClusterHomogenization.Proofs.Conductance.MinimalSetBounds
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLoc
import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRhoLocal

/-!
# Local and stationary versions of `ρ(U)` with conductances

The weighted analogue of `Proofs/Cluster/GeneralRhoLocal.lean`, following `CubeMuLoc.lean`
(Armstrong and Dario, (4.39) and (4.40)). The quantity `ρ(V) = sup_q |q|⁻² ω(V, q)₊` of an
environment `a` (`envCubeRho h a V`, `ā = envCubeAhom h`) is a function of the indicators
`1{P, V res} ν(V, ·)` and `1{P, V res} (-μ(V, ·))` (`envCubeRho_eq_of_indicator_eq`), which read
the conductances of the bonds inside `V` and the conductance-free local datum
`cubeLocalData (openEdges a) V`. The local version `envCubeRhoLoc h V a` is the value of `ρ(V)` at
the extension `a ∘_V w_t` of `a` by the witness of the datum `t` of `a` (`envLocalExtend`). It
equals `ρ(V)` on the good event (`envCubeRhoLoc_eq_of_good`), is nonnegative and measurable
(`measurable_envCubeRho` through the lower semicontinuity of the supremum in the polarization
matrix, `measurable_envCubeRhoLoc`), depends only on the conductances of the bonds in the local
region (`measurable_envCubeRhoLoc_envLocalBondSigma`). The stationary version `envCubeRhoStat` is
the local version on the cube of the same scale at the origin, at the translated environment: it
is exactly translation covariant, its law does not depend on the position of the cube, it is
local, it equals `ρ(V)` on the good event `CubeStatGood`, and stationary versions on cubes with
pairwise disjoint local regions are independent under the environment law
(`indepFun_comp_envCubeRhoStat_sum`). No constant changes: nothing here is quantitative.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

section Rho

variable {P₀ : ProbabilityMeasure ℝ}

/-- `ρ` is determined by the indicators of `ν` and `-μ`. -/
theorem envCubeRho_eq_of_indicator_eq [NeZero d] (h : SourceAssumptions d lam P₀)
    {a a' : Environment d lam} {V V' : TriadicCube d}
    (hν : ∀ ξ, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        envCubeNu a V ξ else 0) =
      if PartitionEvent (openEdges a') ∧ PartitionResolved (openEdges a') V' then
        envCubeNu a' V' ξ else 0)
    (hμ : ∀ q, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        -envCubeMu a V q else 0) =
      if PartitionEvent (openEdges a') ∧ PartitionResolved (openEdges a') V' then
        -envCubeMu a' V' q else 0) :
    envCubeRho h a V = envCubeRho h a' V' := by
  have hω : ∀ q, envCubeOmega h a V q = envCubeOmega h a' V' q := fun q => by
    simp only [envCubeOmega, hν, hμ]
  unfold envCubeRho
  simp only [hω]

/-- The supremum `Φ(P) = sup_q |q|⁻² ((1/2) ∑ qᵢ qⱼ Pᵢⱼ)₊` as a function of the polarization
matrix. -/
noncomputable def quadSup (P : Fin d → Fin d → ℝ) : ℝ :=
  ⨆ q : Fin d → ℝ, max (1 / 2 * ∑ i, ∑ j, q i * q j * P i j) 0 / ∑ i, q i ^ 2

theorem bddAbove_quadSup (P : Fin d → Fin d → ℝ) :
    BddAbove (Set.range fun q : Fin d → ℝ =>
      max (1 / 2 * ∑ i, ∑ j, q i * q j * P i j) 0 / ∑ i, q i ^ 2) := by
  set K : ℝ := 1 / 2 * ∑ i, ∑ j, |P i j| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, Set.forall_mem_range.2 fun q => ?_⟩
  have hS0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact hK0
  · rw [div_le_iff₀ hpos]
    have hqq : ∀ i j, |q i * q j| ≤ ∑ k, q k ^ 2 := fun i j => by
      have hi : q i ^ 2 ≤ ∑ k, q k ^ 2 :=
        Finset.single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hj : q j ^ 2 ≤ ∑ k, q k ^ 2 :=
        Finset.single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (q i + q j), sq_nonneg (q i - q j)]
    have hb : ∑ i, ∑ j, q i * q j * P i j ≤ (∑ i, ∑ j, |P i j|) * ∑ k, q k ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      calc q i * q j * P i j ≤ |q i * q j * P i j| := le_abs_self _
        _ = |q i * q j| * |P i j| := abs_mul _ _
        _ ≤ (∑ k, q k ^ 2) * |P i j| := mul_le_mul_of_nonneg_right (hqq i j) (abs_nonneg _)
        _ = |P i j| * ∑ k, q k ^ 2 := mul_comm _ _
    refine max_le ?_ (by positivity)
    rw [hK]
    nlinarith

theorem measurable_quadSup : Measurable (quadSup (d := d)) := by
  refine LowerSemicontinuous.measurable ?_
  unfold quadSup
  refine lowerSemicontinuous_ciSup (fun P => bddAbove_quadSup P) fun q => ?_
  refine Continuous.lowerSemicontinuous ?_
  fun_prop

/-- `ρ` is the supremum functional `quadSup` of the polarization matrix of `ω`. -/
theorem envCubeRho_eq_quadSup [NeZero d] (h : SourceAssumptions d lam P₀)
    (a : Environment d lam) (U : TriadicCube d) :
    envCubeRho h a U = quadSup fun i j => slopePolar (envCubeOmega h a U) i j := by
  unfold envCubeRho quadSup
  refine iSup_congr fun q => ?_
  rw [← isSlopeQuadratic_envCubeOmega h a U q]

theorem measurable_envCubeOmega [NeZero d] (h : SourceAssumptions d lam P₀) (U : TriadicCube d)
    (q : Fin d → ℝ) : Measurable fun a : Environment d lam => envCubeOmega h a U q := by
  have e : (fun a : Environment d lam => envCubeOmega h a U q) = fun a =>
      ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        envCubeNu a U ((envCubeAhom h)⁻¹ *ᵥ q) else 0) +
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        -envCubeMu a U q else 0)) - ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := rfl
  rw [e]
  exact ((Measurable.ite (measurableSet_envPartitionEvent_resolved (lam := lam) U)
    (measurable_envCubeNu U _) measurable_const).add
      (measurable_neg_envCubeMu_indicator_real U q)).sub measurable_const

/-- `ρ(U)` is measurable. -/
theorem measurable_envCubeRho [NeZero d] (h : SourceAssumptions d lam P₀) (U : TriadicCube d) :
    Measurable fun a : Environment d lam => envCubeRho h a U := by
  have e : (fun a : Environment d lam => envCubeRho h a U) = fun a =>
      quadSup fun i j => slopePolar (envCubeOmega h a U) i j :=
    funext fun a => envCubeRho_eq_quadSup h a U
  rw [e]
  refine measurable_quadSup.comp
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_)
  unfold slopePolar
  exact (((measurable_envCubeOmega h U _).sub (measurable_envCubeOmega h U _)).sub
    (measurable_envCubeOmega h U _))

/-- The value of `ρ(V)` at the extension of `a` by the witness of `t`. -/
noncomputable def envCubeRhoLocOf [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d)
    (t : CubeLocalDatum V) (a : Environment d lam) : ℝ :=
  if EnvLocalRealised lam V t then envCubeRho h (envLocalExtend V t a) V else 0

/-- **The local version of `ρ(V)` with conductances.** -/
noncomputable def envCubeRhoLoc [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d)
    (a : Environment d lam) : ℝ :=
  envCubeRhoLocOf h V (cubeLocalData (openEdges a) V) a

/-- **Agreement with `ρ`** on the good event. -/
theorem envCubeRhoLoc_eq_of_good [NeZero d] (h : SourceAssumptions d lam P₀) {V : TriadicCube d}
    {a : Environment d lam} (ha : CubeLocalGood (openEdges a) V) :
    envCubeRhoLoc h V a = envCubeRho h a V := by
  have hr : EnvLocalRealised lam V (cubeLocalData (openEdges a) V) := ⟨a, ha, rfl⟩
  obtain ⟨hb, hbt⟩ := cubeLocalGood_envLocalExtend hr (a := a) rfl
  set b := envLocalExtend V (cubeLocalData (openEdges a) V) a with hbdef
  obtain ⟨hres, -, hanc⟩ := cubeLocalData_eq_imp ha hb hbt.symm
  have hin : ∀ e : Bond d, (∀ z ∈ e.val, z ∈ V.vertices) → a e = b e := fun e he =>
    (envLocalExtend_of_inside a he).symm
  unfold envCubeRhoLoc envCubeRhoLocOf
  rw [if_pos hr]
  refine envCubeRho_eq_of_indicator_eq h (fun ξ => ?_) fun q => ?_
  · by_cases hrs : PartitionResolved (openEdges a) V
    · rw [if_pos ⟨hb.1, hres.1 hrs⟩, if_pos ⟨ha.1, hrs⟩, envCubeNu_eq_of_bond_eq ξ hin]
    · rw [if_neg fun h' => hrs (hres.2 h'.2), if_neg fun h' => hrs h'.2]
  · by_cases hrs : PartitionResolved (openEdges a) V
    · rw [if_pos ⟨hb.1, hres.1 hrs⟩, if_pos ⟨ha.1, hrs⟩,
        envCubeMu_eq_of_bond_eq_of_anchor_eq (a := a) (a' := b) hin hanc q]
    · rw [if_neg fun h' => hrs (hres.2 h'.2), if_neg fun h' => hrs h'.2]

theorem envCubeRhoLoc_nonneg [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d)
    (a : Environment d lam) : 0 ≤ envCubeRhoLoc h V a := by
  unfold envCubeRhoLoc envCubeRhoLocOf
  split_ifs
  · exact envCubeRho_nonneg h _ _
  · exact le_rfl

theorem measurable_envCubeRhoLoc [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d) :
    Measurable (envCubeRhoLoc h V) := by
  refine measurable_of_measurable_on_countable_fibres
    (fun a : Environment d lam => cubeLocalData (openEdges a) V)
    (fun t => measurable_openEdges (measurableSet_cubeLocalData_eq V t))
    (fun t => envCubeRhoLocOf h V t) (fun t => ?_) fun a => rfl
  unfold envCubeRhoLocOf
  by_cases hr : EnvLocalRealised lam V t
  · simp only [if_pos hr]
    exact (measurable_envCubeRho h V).comp (measurable_envLocalExtend V t)
  · simp only [if_neg hr]
    exact measurable_const

/-- The local version depends only on the conductances of the bonds in the local region. -/
theorem envCubeRhoLoc_eq_of_bond_eq [NeZero d] (h : SourceAssumptions d lam P₀)
    {V : TriadicCube d} {a a' : Environment d lam}
    (hb : ∀ e ∈ localBonds V.localRegion, a e = a' e) :
    envCubeRhoLoc h V a = envCubeRhoLoc h V a' := by
  have hO : ∀ e ∈ localBonds V.localRegion, openEdges a e = openEdges a' e := fun e he => by
    unfold openEdges
    rw [hb e he]
  have hdata := cubeLocalData_eq_of_localBonds (V := V) hO
  have hext : envLocalExtend V (cubeLocalData (openEdges a) V) a =
      envLocalExtend V (cubeLocalData (openEdges a) V) a' := by
    funext e
    by_cases he : ∀ z ∈ e.val, z ∈ V.vertices
    · rw [envLocalExtend_of_inside a he, envLocalExtend_of_inside a' he]
      exact hb e fun z hz => V.vertices_subset_localRegion (he z hz)
    · unfold envLocalExtend
      rw [if_neg he, if_neg he]
  unfold envCubeRhoLoc envCubeRhoLocOf
  rw [hdata]
  simp only [hext]

/-- **Locality of `ρ_loc`**: it is measurable for the σ-algebra of the conductances of the bonds
inside the local region of `V`. -/
theorem measurable_envCubeRhoLoc_envLocalBondSigma [NeZero d] (h : SourceAssumptions d lam P₀)
    (V : TriadicCube d) :
    Measurable[envLocalBondSigma lam V.localRegion] (envCubeRhoLoc h V) :=
  measurable_envBondSigma_of_eq _ (measurable_envCubeRhoLoc h V) fun _ _ hb =>
    envCubeRhoLoc_eq_of_bond_eq h hb

/-- **Independence of the local versions of `ρ`** on cubes with disjoint local regions. -/
theorem indepFun_envCubeRhoLoc [NeZero d] (h : SourceAssumptions d lam P₀) {V W : TriadicCube d}
    (hVW : Disjoint V.localRegion W.localRegion) :
    IndepFun (envCubeRhoLoc h V) (envCubeRhoLoc h W) (environmentLaw d lam P₀ h.carried) :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_envLocalBondSigma h.carried hVW)
      (measurable_envCubeRhoLoc_envLocalBondSigma h V).comap_le)
    (measurable_envCubeRhoLoc_envLocalBondSigma h W).comap_le)

end Rho

section Stationary

variable {P₀ : ProbabilityMeasure ℝ}

/-- Translations of environments compose. -/
theorem envTranslation_envTranslation (c c' : Vertex d) (a : Environment d lam) :
    envTranslation c (envTranslation c' a) = envTranslation (c + c') a := by
  funext e
  change a (bondTranslation (-c') (bondTranslation (-c) e)) = a (bondTranslation (-(c + c')) e)
  rw [bondTranslation_add, neg_add, add_comm]

/-- On the good events, translating the environment and the cube by a multiple of the side
preserves `1{P, V res} ν(V, ξ)`. -/
theorem envCubeNu_indicator_shift_eq_of_good {V : TriadicCube d} {z : Vertex d}
    (hz : ∀ i, V.side ∣ z i) {b : Environment d lam} (hb : CubeLocalGood (openEdges b) V)
    (hb' : CubeLocalGood (openEdges (envTranslation z b)) (V.shift z)) (ξ : Fin d → ℝ) :
    (if PartitionEvent (openEdges (envTranslation z b)) ∧
        PartitionResolved (openEdges (envTranslation z b)) (V.shift z) then
      envCubeNu (envTranslation z b) (V.shift z) ξ else 0) =
      if PartitionEvent (openEdges b) ∧ PartitionResolved (openEdges b) V then
        envCubeNu b V ξ else 0 := by
  have hz' : ∀ i, (3 : ℤ) ^ V.scale ∣ z i := hz
  have hO : openEdges (envTranslation z b) = configurationTranslation z (openEdges b) := rfl
  have hpart : ∀ x ∈ V.vertices,
      partitionCube (configurationTranslation z (openEdges b)) (x + z) =
        (partitionCube (openEdges b) x).shift z := by
    intro x hx
    rw [hO] at hb'
    rw [partitionCube_eq_cappedCube hb' ((TriadicCube.add_mem_shift_iff hz x).2 hx),
      partitionCube_eq_cappedCube hb hx]
    exact cappedCube_goodCubes_translation hz' (openEdges b) x
  by_cases hres : PartitionResolved (openEdges b) V
  · have hres' := (partitionResolved_shift_iff hz hpart).2 hres
    rw [if_pos ⟨hb'.1, by rw [hO]; exact hres'⟩, if_pos ⟨hb.1, hres⟩,
      envCubeNu_envTranslation b hz ξ]
  · have hres' : ¬ PartitionResolved (openEdges (envTranslation z b)) (V.shift z) := by
      rw [hO]
      exact fun h => hres ((partitionResolved_shift_iff hz hpart).1 h)
    rw [if_neg fun h => hres' h.2, if_neg fun h => hres h.2]

/-- On the good events, translating the environment and the cube by a multiple of the side
preserves `1{P, V res} (-μ(V, q))` (real-valued form of `envCubeMu_indicator_shift_eq_of_good`). -/
theorem neg_envCubeMu_indicator_real_shift_eq_of_good {V : TriadicCube d} {z : Vertex d}
    (hz : ∀ i, V.side ∣ z i) {b : Environment d lam} (hb : CubeLocalGood (openEdges b) V)
    (hb' : CubeLocalGood (openEdges (envTranslation z b)) (V.shift z)) (q : Fin d → ℝ) :
    (if PartitionEvent (openEdges (envTranslation z b)) ∧
        PartitionResolved (openEdges (envTranslation z b)) (V.shift z) then
      -envCubeMu (envTranslation z b) (V.shift z) q else 0) =
      if PartitionEvent (openEdges b) ∧ PartitionResolved (openEdges b) V then
        -envCubeMu b V q else 0 := by
  have hz' : ∀ i, (3 : ℤ) ^ V.scale ∣ z i := hz
  have hO : openEdges (envTranslation z b) = configurationTranslation z (openEdges b) := rfl
  have hpart : ∀ x ∈ V.vertices,
      partitionCube (configurationTranslation z (openEdges b)) (x + z) =
        (partitionCube (openEdges b) x).shift z := by
    intro x hx
    rw [hO] at hb'
    rw [partitionCube_eq_cappedCube hb' ((TriadicCube.add_mem_shift_iff hz x).2 hx),
      partitionCube_eq_cappedCube hb hx]
    exact cappedCube_goodCubes_translation hz' (openEdges b) x
  by_cases hres : PartitionResolved (openEdges b) V
  · have hres' := (partitionResolved_shift_iff hz hpart).2 hres
    rw [if_pos ⟨hb'.1, by rw [hO]; exact hres'⟩, if_pos ⟨hb.1, hres⟩,
      envCubeMu_envTranslation_of_partition b hres hz hpart q]
  · have hres' : ¬ PartitionResolved (openEdges (envTranslation z b)) (V.shift z) := by
      rw [hO]
      exact fun h => hres ((partitionResolved_shift_iff hz hpart).1 h)
    rw [if_neg fun h => hres' h.2, if_neg fun h => hres h.2]

/-- **The stationary local version of `ρ(V)`**: the local version on the cube of the same scale
at the origin, at the environment translated by `-center V`. -/
noncomputable def envCubeRhoStat [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d)
    (a : Environment d lam) : ℝ :=
  envCubeRhoLoc h V.atOrigin (envTranslation (-V.center) a)

/-- **Exact translation covariance.** -/
theorem envCubeRhoStat_shift [NeZero d] (h : SourceAssumptions d lam P₀) {V : TriadicCube d}
    {z : Vertex d} (hz : ∀ i, V.side ∣ z i) (a : Environment d lam) :
    envCubeRhoStat h (V.shift z) (envTranslation z a) = envCubeRhoStat h V a := by
  unfold envCubeRhoStat
  rw [TriadicCube.atOrigin_shift, envTranslation_envTranslation,
    TriadicCube.center_shift_eq_add hz, show -(V.center + z) + z = -V.center by abel]

theorem measurable_envCubeRhoStat [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d) :
    Measurable (envCubeRhoStat h V) :=
  (measurable_envCubeRhoLoc h _).comp (envTranslationMeasurableEquiv (lam := lam) _).measurable

theorem envCubeRhoStat_nonneg [NeZero d] (h : SourceAssumptions d lam P₀) (V : TriadicCube d)
    (a : Environment d lam) : 0 ≤ envCubeRhoStat h V a :=
  envCubeRhoLoc_nonneg h _ _

/-- **Stationarity in law** of `ρ_stat` (Armstrong and Dario, (4.40)). -/
theorem map_envCubeRhoStat_shift [NeZero d] (h : SourceAssumptions d lam P₀) {V : TriadicCube d}
    {z : Vertex d} (hz : ∀ i, V.side ∣ z i) :
    (environmentLaw d lam P₀ h.carried).map (envCubeRhoStat h (V.shift z)) =
      (environmentLaw d lam P₀ h.carried).map (envCubeRhoStat h V) := by
  have hmp := measurePreserving_envTranslation h.carried z
  have e : envCubeRhoStat h V = envCubeRhoStat h (V.shift z) ∘ envTranslation z :=
    funext fun a => (envCubeRhoStat_shift h hz a).symm
  rw [e, ← Measure.map_map (measurable_envCubeRhoStat h _) hmp.measurable, hmp.map_eq]

/-- Translating by `-center V` carries agreement on the local bonds of `V` to agreement on the
local bonds of the cube at the origin. -/
theorem envTranslation_eq_on_localBonds_atOrigin {V : TriadicCube d} {a a' : Environment d lam}
    (hb : ∀ e ∈ localBonds V.localRegion, a e = a' e) :
    ∀ e ∈ localBonds V.atOrigin.localRegion,
      envTranslation (-V.center) a e = envTranslation (-V.center) a' e := by
  intro e he
  change a (bondTranslation (- -V.center) e) = a' (bondTranslation (- -V.center) e)
  rw [neg_neg]
  refine hb _ fun x hx => ?_
  rw [bondTranslation_val, Sym2.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := he y hy
  change ∀ i, |y i - V.atOrigin.center i| ≤ 7 * V.atOrigin.side at hy'
  change ∀ i, |(y + V.center) i - V.center i| ≤ 7 * V.side
  intro i
  have := hy' i
  have hc : V.atOrigin.center i = 0 := by
    change V.atOrigin.side * 0 = 0
    rw [mul_zero]
  rw [hc, sub_zero] at this
  have hs : V.atOrigin.side = V.side := rfl
  rw [hs] at this
  simpa only [Pi.add_apply, add_sub_cancel_right] using this

/-- The stationary version depends only on the conductances of the bonds in the local region. -/
theorem envCubeRhoStat_eq_of_bond_eq [NeZero d] (h : SourceAssumptions d lam P₀)
    {V : TriadicCube d} {a a' : Environment d lam}
    (hb : ∀ e ∈ localBonds V.localRegion, a e = a' e) :
    envCubeRhoStat h V a = envCubeRhoStat h V a' :=
  envCubeRhoLoc_eq_of_bond_eq h (envTranslation_eq_on_localBonds_atOrigin hb)

/-- **Locality of `ρ_stat`.** -/
theorem measurable_envCubeRhoStat_envLocalBondSigma [NeZero d] (h : SourceAssumptions d lam P₀)
    (V : TriadicCube d) :
    Measurable[envLocalBondSigma lam V.localRegion] (envCubeRhoStat h V) :=
  measurable_envBondSigma_of_eq _ (measurable_envCubeRhoStat h V) fun _ _ hb =>
    envCubeRhoStat_eq_of_bond_eq h hb

/-- **Agreement with `ρ`** on the good event of the stationary versions. -/
theorem envCubeRhoStat_eq_of_good [NeZero d] (h : SourceAssumptions d lam P₀) {V : TriadicCube d}
    {a : Environment d lam} (hg : CubeStatGood (openEdges a) V) :
    envCubeRhoStat h V a = envCubeRho h a V := by
  unfold envCubeRhoStat
  rw [envCubeRhoLoc_eq_of_good h (a := envTranslation (-V.center) a) hg.2]
  have h2 : CubeLocalGood (openEdges (envTranslation V.center
      (envTranslation (-V.center) a))) (V.atOrigin.shift V.center) := by
    rw [envTranslation_envTranslation_neg, V.atOrigin_shift_center]
    exact hg.1
  have hν := envCubeNu_indicator_shift_eq_of_good V.atOrigin_side_dvd_center
    (b := envTranslation (-V.center) a) hg.2 h2
  have hμ := neg_envCubeMu_indicator_real_shift_eq_of_good V.atOrigin_side_dvd_center
    (b := envTranslation (-V.center) a) hg.2 h2
  rw [envTranslation_envTranslation_neg, V.atOrigin_shift_center] at hν hμ
  exact (envCubeRho_eq_of_indicator_eq h hν hμ).symm

/-- **Independence of stationary local versions over pairwise disjoint regions**: for cubes with
pairwise disjoint local regions, a function of `ρ_stat` at one cube is independent of the sum of
the same function over any set of the others. -/
theorem indepFun_comp_envCubeRhoStat_sum [NeZero d] (h : SourceAssumptions d lam P₀) {ι : Type*}
    (V : ι → TriadicCube d) {g : ℝ → ℝ} (hg : Measurable g) {s : Finset ι}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i).localRegion (V j).localRegion)
    {i : ι} (hi : i ∈ s) {T : Finset ι} (hT : T ⊆ s) (hiT : i ∉ T) :
    IndepFun (fun a => g (envCubeRhoStat h (V i) a))
      (fun a => ∑ j ∈ T, g (envCubeRhoStat h (V j) a)) (environmentLaw d lam P₀ h.carried) := by
  set R : Set (Vertex d) := ⋃ j ∈ T, (V j).localRegion with hR
  have hdR : Disjoint (V i).localRegion R := by
    rw [hR, Set.disjoint_iUnion_right]
    intro j
    rw [Set.disjoint_iUnion_right]
    intro hj
    exact hdisj i hi j (hT hj) fun h => hiT (h ▸ hj)
  have hmi : Measurable[envLocalBondSigma lam (V i).localRegion]
      (fun a => g (envCubeRhoStat h (V i) a)) :=
    hg.comp (measurable_envCubeRhoStat_envLocalBondSigma h (V i))
  have hmT : Measurable[envLocalBondSigma lam R]
      (fun a => ∑ j ∈ T, g (envCubeRhoStat h (V j) a)) := by
    refine measurable_envBondSigma_of_eq _ (Finset.measurable_sum T fun j _ =>
      hg.comp (measurable_envCubeRhoStat h (V j))) fun a a' hb =>
      Finset.sum_congr rfl fun j hj => ?_
    have hsub : (V j).localRegion ⊆ R := by
      rw [hR]
      exact fun x hx => Set.mem_iUnion₂.2 ⟨j, hj, hx⟩
    exact congrArg g (envCubeRhoStat_eq_of_bond_eq h
      fun e he => hb e (localBonds_subset_localBonds hsub he))
  exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_envLocalBondSigma h.carried hdR) hmi.comap_le)
    hmT.comap_le)

end Stationary

end Rigidity.Conductance
