import PercolationClusterHomogenization.Proofs.Conductance.Quantities
import PercolationClusterHomogenization.Proofs.Conductance.Environment
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuClosureMajorants
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments
import PercolationClusterHomogenization.Proofs.Partition.IntegerCubeLatticeConnected

/-!
# A partition-size majorant of `μ(U, q)` with conductances and its integrability

For an environment `a` with conductances in `{0} ∪ [λ, 1]` on the partition event and a
lattice-connected finite set `U`, the energy of the minimizer of `μ(U, q)` on `C_*(U)` is at most
`(2d / λ) (Σ_i |q_i|)² C₃² Σ_{z ∈ C_*(U)} size(𝒫(z))^{2(d-1)}` (`envForm_envMu_minimizer_le`), where
`C₃ = coarseGradConstant d` is the constant of Lemma 3.3 with `s = 1` (AD18.tex:1214–1227). The
proof follows that of the unit-conductance bound `finiteClusterForm_partitionClosureMuMinimizer_le`
(Lemma 3.3 and Corollary 2.10, AD18.tex:1115–1120): the argument is repeated for the weighted
minimizer, whose energy dominates `λ` times the unit energy of the occupied edges. By the first
variation, `−μ(U, q)` is half this energy divided by `|cl_𝒫(U)| ≥ |U|`, so
`|μ(U, q)| |U| ≤ (d / λ) (Σ_i |q_i|)² C₃² Σ_{z ∈ U} size(𝒫(z))^{3d-2}` (`abs_envMu_mul_card_le`).
For a triadic cube the majorant is integrable under the law of the environment, since the occupied
edges have the Bernoulli bond law and the partition sizes have all moments
(`exists_integrable_majorant_envMu`); hence `μ(U, q)` is integrable as soon as it is measurable
(`integrable_envMu_of_aestronglyMeasurable`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted energy dominates `λ` times the unit energy of the occupied edges. -/
theorem lam_mul_finiteClusterForm_le_envForm (a : Environment d lam) (S : Finset (Vertex d))
    (u : FiniteClusterFun S) :
    (lam : ℝ) * finiteClusterForm (openEdges a) S u u ≤ envForm a S u u := by
  classical
  rw [finiteClusterForm_apply, envForm_apply, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hc := edgeConductance_mem_Icc a x.1 y.1
  have hnn : 0 ≤ edgeConductance a x.1 y.1 * (u x - u y) ^ 2 :=
    mul_nonneg hc.1 (sq_nonneg _)
  have heq : (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) =
      edgeConductance a x.1 y.1 * (u x - u y) ^ 2 := by ring
  rw [heq]
  split_ifs with hadj
  · have h := lam_le_edgeConductance a hadj
    have h2 : (u x - u y) * (u x - u y) = (u x - u y) ^ 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · rw [mul_zero]
    exact hnn

/-- **The energy bound for the minimizer of `μ(U, q)`.** On the partition event, for a
lattice-connected finite set `U` and a function `u` on `C_*(U)` with
`⟨∇u, a∇u⟩ = ⟨q, ∇[u]_𝒫⟩` (the first variation of `μ(U, q)` tested against `u`), the energy of `u`
is at most `(2d / λ) (Σ_i |q_i|)² C₃² Σ_{z ∈ C_*(U)} size(𝒫(z))^{2(d-1)}`. -/
theorem envForm_le_of_eq_muPairing (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : Finset (Vertex d)}
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ)
    {u : FiniteClusterFun (envCluster a U)}
    (hu : envForm a (envCluster a U) u u = partitionClosureMuPairing (openEdges a) U q u) :
    envForm a (envCluster a U) u u ≤
      (2 * (d : ℝ) / lam) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        partitionSizeSum (openEdges a) (envCluster a U) (2 * (d - 1)) := by
  classical
  let S := envCluster a U
  let T := partitionClosure (openEdges a) U
  let f := partitionClosureCoarsen (openEdges a) U u
  let E := envForm a S u u
  let Eu := finiteClusterForm (openEdges a) S u u
  let H := ∑ i, |q i|
  let M := partitionSizeSum (openEdges a) S (2 * (d - 1))
  let C := coarseGradConstant d
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hℓ : E = latticeEdgePairing T (fun _ => q) f :=
    hu.trans (partitionClosureMuPairing_apply q u)
  have hE : 0 ≤ E := envForm_self_nonneg a S u
  have hEu : Eu ≤ E / lam := by
    rw [le_div_iff₀ hlam, mul_comm]
    exact lam_mul_finiteClusterForm_le_envForm a S u
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  have hpair := abs_latticeEdgePairing_le_sum_gradNormIn_of_support (S := T) (T := T)
    (fun _ hx => hx) (fun _ => q) hH (fun _ i => abs_le_sum_abs q i)
    (fun _ hx hnot _ _ => (hnot hx).elim) f
  rw [← hℓ, abs_of_nonneg hE] at hpair
  have hsq := (sq_le_sq₀ hE (hE.trans hpair)).2 hpair
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hnorm := partitionClosure_sq_sum_coarseGradient_le hd hP U hU
    (fun x => finiteClusterEval S x u)
  rw [sum_gradNormIn_sq_eq_finiteClusterForm] at hnorm
  change (∑ x ∈ T, gradNormIn (nearestNeighborGraph d) T f x) ^ 2 ≤ C ^ 2 * M * Eu at hnorm
  have hK : 0 ≤ (2 * (d : ℝ) / lam) * H ^ 2 * C ^ 2 * M := by positivity
  change E ≤ (2 * (d : ℝ) / lam) * H ^ 2 * C ^ 2 * M
  refine le_of_sq_le_mul_self_of_nonneg hE hK (hsq.trans ?_)
  calc
    _ ≤ (H ^ 2 * (2 * (d : ℝ))) * (C ^ 2 * M * Eu) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ (H ^ 2 * (2 * (d : ℝ))) * (C ^ 2 * M * (E / lam)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hEu (mul_nonneg (sq_nonneg _) hM)) (by positivity)
    _ = _ := by ring

/-- **The energy bound for the minimizer of `μ(U, q)`**, for the minimizer of
`exists_envMu_minimizer`: with the first variation `⟨∇w, a∇u⟩ = ⟨q, ∇[w]_𝒫⟩` for `w ∈ A_*(U)`, the
energy of `u` is at most `(2d / λ) (Σ_i |q_i|)² C₃² Σ_{z ∈ C_*(U)} size(𝒫(z))^{2(d-1)}`. -/
theorem envForm_envMu_minimizer_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : Finset (Vertex d)}
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) {u : envHarmonic a U}
    (hu : ∀ w : envHarmonic a U,
      envForm a (envCluster a U) w u = partitionClosureMuPairing (openEdges a) U q w) :
    envForm a (envCluster a U) u u ≤
      (2 * (d : ℝ) / lam) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        partitionSizeSum (openEdges a) (envCluster a U) (2 * (d - 1)) :=
  envForm_le_of_eq_muPairing hd hP hU q (hu u)

/-- A finite set lies in its closure on the partition event. -/
theorem card_le_card_envClosure {a : Environment d lam} (hP : PartitionEvent (openEdges a))
    (U : Finset (Vertex d)) : U.card ≤ (envClosure a U).card :=
  Finset.card_le_card fun x hx =>
    mem_partitionClosure.2 ⟨x, hx, mem_partitionCube hP x⟩

/-- **A partition-size bound of `μ(U, q)`.** On the partition event, for a lattice-connected finite
set `U`, `|μ(U, q)| |U| ≤ (d / λ) (Σ_i |q_i|)² C₃² Σ_{z ∈ U} size(𝒫(z))^{2(d-1)+d}`: by the first
variation `−μ(U, q) |cl_𝒫(U)| = ½ ⟨∇u, a∇u⟩` at the minimizer, the energy bound
`envForm_envMu_minimizer_le`, `|U| ≤ |cl_𝒫(U)|` and the bound of the cluster moment by the moment
on the original domain (`partitionSizeSum_partitionClosureClusterVertices_le`). -/
theorem abs_envMu_mul_card_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : Finset (Vertex d)}
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) :
    |envMu a U q| * (U.card : ℝ) ≤
      ((d : ℝ) / lam) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        partitionSizeSum (openEdges a) U (2 * (d - 1) + d) := by
  obtain ⟨u, hvar, hmu⟩ := exists_envMu_minimizer hd hP U q
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hE := envForm_envMu_minimizer_le hd hP hU q hvar
  have hMle := partitionSizeSum_partitionClosureClusterVertices_le hP U (2 * (d - 1))
  have hM0 : 0 ≤ partitionSizeSum (openEdges a) U (2 * (d - 1) + d) :=
    partitionSizeSum_nonneg _ _
  have hC : 0 ≤ ((d : ℝ) / lam) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 := by positivity
  have hcard := card_le_card_envClosure hP U
  have hcardR : (U.card : ℝ) ≤ ((envClosure a U).card : ℝ) := by exact_mod_cast hcard
  rcases Nat.eq_zero_or_pos (envClosure a U).card with h0 | hpos
  · have hU0 : U.card = 0 := Nat.le_zero.1 (h0 ▸ hcard)
    rw [hU0, Nat.cast_zero, mul_zero]
    exact mul_nonneg hC hM0
  · have hposR : (0 : ℝ) < ((envClosure a U).card : ℝ) := by exact_mod_cast hpos
    have hmuval : envMu a U q * ((envClosure a U).card : ℝ) =
        -(envForm a (envCluster a U) u u / 2) := by
      rw [hmu, envMuObjective, div_mul_cancel₀ _ hposR.ne']
      have := hvar u
      linarith
    have hnonneg : 0 ≤ envForm a (envCluster a U) u u := envForm_self_nonneg a _ _
    have habs : |envMu a U q| * ((envClosure a U).card : ℝ) =
        envForm a (envCluster a U) u u / 2 := by
      have h1 : |envMu a U q| * ((envClosure a U).card : ℝ) =
          |envMu a U q * ((envClosure a U).card : ℝ)| := by
        rw [abs_mul, abs_of_pos hposR]
      rw [h1, hmuval, abs_neg, abs_of_nonneg (div_nonneg hnonneg zero_le_two)]
    calc |envMu a U q| * (U.card : ℝ) ≤ |envMu a U q| * ((envClosure a U).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcardR (abs_nonneg _)
      _ = envForm a (envCluster a U) u u / 2 := habs
      _ ≤ ((2 * (d : ℝ) / lam) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
            partitionSizeSum (openEdges a) (envCluster a U) (2 * (d - 1))) / 2 := by linarith
      _ = (((d : ℝ) / lam) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2) *
            partitionSizeSum (openEdges a) (envCluster a U) (2 * (d - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMle hC

/-- The pointwise bound of `|μ(U, q)|` on the partition event for a nonempty lattice-connected
finite set: `|μ(U, q)| ≤ (d / λ) (Σ_i |q_i|)² C₃² |U|⁻¹ Σ_{z ∈ U} size(𝒫(z))^{2(d-1)+d}`. -/
theorem abs_envMu_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : Finset (Vertex d)} (hne : U.Nonempty)
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) :
    |envMu a U q| ≤
      ((d : ℝ) / lam) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        partitionSizeSum (openEdges a) U (2 * (d - 1) + d) / (U.card : ℝ) := by
  have hpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  rw [le_div_iff₀ hpos]
  exact abs_envMu_mul_card_le hd hP hU q

/-- **An integrable majorant of `μ(U, q)`.** For a triadic cube `U` there is a function `G` of the
environment, integrable under the law of the environment and independent of `q`, with
`|μ(U, q)| ≤ (Σ_i |q_i|)² G` almost surely for every `q`: `G` is a constant multiple of the sum of
the `(3d-2)`-th powers of the partition sizes of the occupied edges over the vertices of `U`. -/
theorem exists_integrable_majorant_envMu [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (U : TriadicCube d) :
    ∃ G : Environment d lam → ℝ, Integrable G (environmentLaw d lam P₀ h.carried) ∧
      ∀ᵐ a ∂(environmentLaw d lam P₀ h.carried), ∀ q : Fin d → ℝ,
        |envMu a U.toIntegerCube.vertices q| ≤ (∑ i, |q i|) ^ 2 * G a := by
  have hd : 0 < d := by have := h.two_le; omega
  obtain ⟨θ, -, hmom⟩ := exists_integral_sum_stoppingSize_pow_le h.two_le h.supercritical
  have hvol := U.latticeVolume_pos
  set K : ℝ := ((d : ℝ) / lam) * coarseGradConstant d ^ 2 / U.latticeVolume with hK
  set g : Configuration d → ℝ := fun ω => K * ∑ z ∈ U.toIntegerCube.vertices,
    TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * (d - 1) + d) with hg
  have hgint : Integrable g (latticeBondLaw d (openProbability P₀)) :=
    (hmom (2 * (d - 1) + d) U.toIntegerCube.vertices).1.const_mul K
  have hmap : Integrable g ((environmentLaw d lam P₀ h.carried).map openEdges) := by
    rw [environmentLaw_map_openEdges h.carried]
    exact hgint
  refine ⟨fun a => g (openEdges a),
    (integrable_map_measure hmap.aestronglyMeasurable
      measurable_openEdges.aemeasurable).1 hmap, ?_⟩
  filter_upwards [ae_openEdges h.carried (ae_partitionEvent h.two_le h.supercritical)]
    with a hP q
  have hb := abs_envMu_mul_card_le hd hP (IntegerCube.latticeConnected U.toIntegerCube) q
  rw [U.card_toIntegerCube_vertices] at hb
  refine le_of_mul_le_mul_right (hb.trans_eq ?_) hvol
  simp only [hg, hK, partitionSizeSum]
  field_simp

/-- **Integrability of `μ(U, q)` from its measurability.** For a triadic cube `U`, if
`a ↦ μ(U, q)` is almost everywhere strongly measurable for the law of the environment, it is
integrable: `|μ(U, q)|` has the integrable majorant of `exists_integrable_majorant_envMu`, a
variant of the bound of Armstrong and Dario, Lemma 4.4 (AD18.tex:1900–1925), with the exponent
`3d - 2` and the average over `U` of the partition sizes. -/
theorem integrable_envMu_of_aestronglyMeasurable [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (U : TriadicCube d) (q : Fin d → ℝ)
    (hm : AEStronglyMeasurable (fun a => envMu a U.toIntegerCube.vertices q)
      (environmentLaw d lam P₀ h.carried)) :
    Integrable (fun a => envMu a U.toIntegerCube.vertices q)
      (environmentLaw d lam P₀ h.carried) := by
  obtain ⟨G, hG, hle⟩ := exists_integrable_majorant_envMu h U
  refine (hG.const_mul ((∑ i, |q i|) ^ 2)).mono' hm ?_
  filter_upwards [hle] with a ha
  rw [Real.norm_eq_abs]
  exact ha q

end Rigidity.Conductance
