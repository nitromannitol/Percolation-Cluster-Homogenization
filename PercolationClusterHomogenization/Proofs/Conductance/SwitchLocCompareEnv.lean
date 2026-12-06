import PercolationClusterHomogenization.Proofs.Conductance.SwitchLocLocalEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSwitchLocCompare

/-!
# The pointwise comparison of display (5.31) with conductances

The weighted version of `Proofs/Cluster/GeneralSwitchLocCompare.lean` (the part used by
Lemma 5.7). The pairing `ℓ_h(w)` with the gradient of the coarsening, the norms
`cubeEdgeNormSq`, the restricted fields and the counting are those of the unit file and are reused.
The Dirichlet form is `envForm a (crossingClusterVertices (openEdges a) U)`, written `𝓑[a, U]`.

* **Constant change.** The unit bound `ℓ_h(w)² ≤ K² W^{2d-1} ‖h‖² · 2 B(w, w)`
  (`cubeFieldPairing_sq_le_of_scale_le`) holds with `B` the weighted form and the constant `K²`
  replaced by `λ⁻¹ K²`, since `λ B_{open} ≤ B_a` (`lam_mul_cubeForm_le_envForm`)
  (`envFieldPairing_sq_le_of_scale_le`).
* The second variation comparison (`sq_envFieldPairing_sub_le`) is abstract in the form.
* The deterministic bound of the subcube pairing, `|X| ≤ 2d λ⁻¹ K² 3^{(2d-1)n} G Q`
  (`abs_envSubcubePairing_le`), and the localization step, with `λ⁻²` in front of
  `576 d³ K⁴ G² Q² 3^{(4d-1)k} / 3ⁿ` (`sq_sub_envSwitchLocValue_le`), follow from the first
  variations with the weighted minimizer and the weighted `μ_{g,p}`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted Dirichlet form of the crossing cluster of `U`. -/
local notation "𝓑[" a ", " U "]" => envForm a (crossingClusterVertices (openEdges a) U)

/-- **The weighted bound for the field pairing**: `ℓ_h(w)² ≤ λ⁻¹ K² W^{2d-1} ‖h‖² · 2 B_a(w, w)`
(`cubeFieldPairing_sq_le_of_scale_le`). -/
theorem envFieldPairing_sq_le_of_scale_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {V : TriadicCube d}
    (hV : PartitionResolved (openEdges a) V) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ z ∈ crossingClusterVertices (openEdges a) V,
      (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W)
    (h : Vertex d → Fin d → ℝ) (w : CubeFun (openEdges a) V) :
    cubeFieldPairing (openEdges a) V h w ^ 2 ≤
      (lam : ℝ)⁻¹ * (coarseGradConstant d ^ 2 * W ^ (2 * d - 1)) * cubeEdgeNormSq V h *
        (2 * 𝓑[a, V] w w) := by
  have hl : 0 < (lam : ℝ) := lam.2.1
  have h1 := cubeFieldPairing_sq_le_of_scale_le hd hP hV hW h w
  have h2 := lam_mul_cubeForm_le_envForm a V w
  have hN := cubeEdgeNormSq_nonneg V h
  have hc : 0 ≤ coarseGradConstant d ^ 2 * W ^ (2 * d - 1) * cubeEdgeNormSq V h := by
    positivity
  have h3 : cubeForm (openEdges a) V w w ≤ (lam : ℝ)⁻¹ * 𝓑[a, V] w w := by
    rw [← mul_le_mul_iff_of_pos_left hl, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
    exact h2
  refine h1.trans ?_
  calc _ ≤ coarseGradConstant d ^ 2 * W ^ (2 * d - 1) * cubeEdgeNormSq V h *
        (2 * ((lam : ℝ)⁻¹ * 𝓑[a, V] w w)) := mul_le_mul_of_nonneg_left (by linarith) hc
    _ = _ := by ring

/-- The squared difference of the field pairings of two solutions of the weighted equation is
bounded in terms of the differences of the pairing fields and of the right-hand sides. -/
theorem sq_envFieldPairing_sub_le {a : Environment d lam} {U : TriadicCube d}
    {g g' q q' : Vertex d → Fin d → ℝ} {u u' : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U) (hu' : u' ∈ envCubeHarmonic a U)
    (hv : ∀ w ∈ envCubeHarmonic a U, 𝓑[a, U] w u = cubeFieldPairing (openEdges a) U q w)
    (hv' : ∀ w ∈ envCubeHarmonic a U, 𝓑[a, U] w u' = cubeFieldPairing (openEdges a) U q' w)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (h : Vertex d → Fin d → ℝ) (w : CubeFun (openEdges a) U),
      cubeFieldPairing (openEdges a) U h w ^ 2 ≤ K * cubeEdgeNormSq U h * (2 * 𝓑[a, U] w w)) :
    (cubeFieldPairing (openEdges a) U g u - cubeFieldPairing (openEdges a) U g' u') ^ 2 ≤
      8 * K ^ 2 * (cubeEdgeNormSq U g * cubeEdgeNormSq U (q - q') +
        cubeEdgeNormSq U (g - g') * cubeEdgeNormSq U q') := by
  have hδA : u - u' ∈ envCubeHarmonic a U := sub_mem hu hu'
  have hBnn : ∀ w : CubeFun (openEdges a) U, 0 ≤ 𝓑[a, U] w w :=
      fun w => envForm_self_nonneg a (crossingClusterVertices (openEdges a) U) w
  have hBδ : 𝓑[a, U] (u - u') (u - u') = cubeFieldPairing (openEdges a) U (q - q') (u - u') := by
    rw [map_sub, hv _ hδA, hv' _ hδA, cubeFieldPairing_sub]
  have hBδle : 𝓑[a, U] (u - u') (u - u') ≤ 2 * (K * cubeEdgeNormSq U (q - q')) :=
    le_two_mul_of_le_abs_of_sq_le (X := cubeFieldPairing (openEdges a) U (q - q') (u - u')) (hBnn _)
      (mul_nonneg hK0 (cubeEdgeNormSq_nonneg _ _)) (by rw [hBδ]; exact le_abs_self _) (hK _ _)
  have hBu' : 𝓑[a, U] u' u' = cubeFieldPairing (openEdges a) U q' u' := hv' u' hu'
  have hBu'le : 𝓑[a, U] u' u' ≤ 2 * (K * cubeEdgeNormSq U q') :=
    le_two_mul_of_le_abs_of_sq_le (X := cubeFieldPairing (openEdges a) U q' u') (hBnn u')
      (mul_nonneg hK0 (cubeEdgeNormSq_nonneg _ _)) (by rw [hBu']; exact le_abs_self _) (hK _ u')
  have hsplit : cubeFieldPairing (openEdges a) U g u - cubeFieldPairing (openEdges a) U g' u' =
      cubeFieldPairing (openEdges a) U g (u - u') + cubeFieldPairing (openEdges a) U (g - g') u' :=
          by
    rw [cubeFieldPairing_sub, map_sub]
    ring
  have h1 := hK g (u - u')
  have h2 := hK (g - g') u'
  have hng := cubeEdgeNormSq_nonneg U g
  have hngg := cubeEdgeNormSq_nonneg U (g - g')
  have hnq := cubeEdgeNormSq_nonneg U (q - q')
  have hnq' := cubeEdgeNormSq_nonneg U q'
  rw [hsplit]
  generalize cubeFieldPairing (openEdges a) U g (u - u') = s₁ at h1 ⊢
  generalize cubeFieldPairing (openEdges a) U (g - g') u' = s₂ at h2 ⊢
  generalize 𝓑[a, U] (u - u') (u - u') = B₁ at h1 hBδle
  generalize 𝓑[a, U] u' u' = B₂ at h2 hBu'le
  generalize cubeEdgeNormSq U g = Ng at h1 hng ⊢
  generalize cubeEdgeNormSq U (g - g') = Ngg at h2 hngg ⊢
  generalize cubeEdgeNormSq U (q - q') = Nq at hBδle hnq ⊢
  generalize cubeEdgeNormSq U q' = Nq' at hBu'le hnq' ⊢
  have hsq : (s₁ + s₂) ^ 2 ≤ 2 * s₁ ^ 2 + 2 * s₂ ^ 2 := by nlinarith [sq_nonneg (s₁ - s₂)]
  have h1' : s₁ ^ 2 ≤ K * Ng * (2 * (2 * (K * Nq))) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK0 hng))
  have h2' : s₂ ^ 2 ≤ K * Ngg * (2 * (2 * (K * Nq'))) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK0 hngg))
  have e : 8 * K ^ 2 * (Ng * Nq + Ngg * Nq') =
      2 * (K * Ng * (2 * (2 * (K * Nq)))) + 2 * (K * Ngg * (2 * (2 * (K * Nq')))) := by ring
  rw [e]
  linarith

/-- **A deterministic bound for the subcube pairing**: `|X| ≤ 2d λ⁻¹ K² 3^{(2d-1)n} G Q`. -/
theorem abs_envSubcubePairing_le (hd : 0 < d) (V : TriadicCube d) (q : Fin d → ℝ)
    {g : Vertex d → Fin d → ℝ} {G : ℝ} (hg : ∀ x i, |g x i| ≤ G) (a : Environment d lam) :
    |latticeEdgePairing V.toIntegerCube.vertices g
        (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor (openEdges
            a) x)) /
          V.latticeVolume| ≤
      2 * d * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ V.scale) ^ (2 * d - 1) * G *
        ∑ i, |q i| := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0 ⟨0, hd⟩)
  set Q := ∑ i, |q i| with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hv0 := V.latticeVolume_pos
  have hl : 0 < (lam : ℝ) := lam.2.1
  by_cases hω : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
  · obtain ⟨hP, hV⟩ := hω
    set K := (lam : ℝ)⁻¹ * (coarseGradConstant d ^ 2 * ((3 : ℝ) ^ V.scale) ^ (2 * d - 1)) with hKdef
    have hK0 : 0 ≤ K := by positivity
    have hK : ∀ (h : Vertex d → Fin d → ℝ) (w : CubeFun (openEdges a) V),
        cubeFieldPairing (openEdges a) V h w ^ 2 ≤ K * cubeEdgeNormSq V h * (2 * 𝓑[a, V] w w) :=
      fun h w => envFieldPairing_sq_le_of_scale_le hd hP hV (by positivity)
        (three_pow_partitionCube_scale_le hV) h w
    obtain ⟨hu, hv⟩ := envCubeMuMinimizer_spec hd hP hV q
    have hv' : ∀ w ∈ envCubeHarmonic a V, 𝓑[a, V] w (envCubeMuMinimizer a V q) =
        cubeFieldPairing (openEdges a) V (fun _ => q) w := fun w hw => by
      rw [hv w hw, cubeCoarsePairing_eq_cubeFieldPairing_const, cubeFluxPairing_zero_slope,
        add_zero]
    have hB : 𝓑[a, V] (envCubeMuMinimizer a V q) (envCubeMuMinimizer a V q) ≤
        2 * (K * cubeEdgeNormSq V (fun _ => q)) :=
      le_two_mul_of_le_abs_of_sq_le (X := cubeFieldPairing (openEdges a) V (fun _ => q) _)
        (envForm_self_nonneg a (crossingClusterVertices (openEdges a) V) _) (mul_nonneg hK0
            (cubeEdgeNormSq_nonneg _ _))
        (by rw [← hv' _ hu]; exact le_abs_self _) (hK _ _)
    have hq := cubeEdgeNormSq_le V (h := fun _ => q) (H := Q) fun _ i => abs_le_sum_abs q i
    have hgN := cubeEdgeNormSq_le V hg
    have h1 := hK g (envCubeMuMinimizer a V q)
    rw [← cubeFieldPairing_eq_latticeEdgePairing, abs_div, abs_of_pos hv0, div_le_iff₀ hv0]
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    have hBn :=
        envForm_self_nonneg a (crossingClusterVertices (openEdges a) V) (envCubeMuMinimizer a V q)
    have hstep : K * cubeEdgeNormSq V g *
        (2 * 𝓑[a, V] (envCubeMuMinimizer a V q) (envCubeMuMinimizer a V q)) ≤
        K * (d * V.latticeVolume * G ^ 2) * (2 * (2 * (K * (d * V.latticeVolume * Q ^ 2)))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hgN hK0) ?_ (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left hq hK0
      linarith
    refine h1.trans (hstep.trans (le_of_eq ?_))
    rw [hKdef]
    ring
  · have h0 : envCubeMuMinimizer a V q = 0 := by
      rw [envCubeMuMinimizer, dif_neg fun h => hω ⟨h.2.1, h.2.2⟩]
    rw [h0]
    simp only [map_zero, Pi.zero_apply]
    have hz : latticeEdgePairing V.toIntegerCube.vertices g (fun _ => (0 : ℝ)) = 0 := by
      simp [latticeEdgePairing]
    rw [hz, zero_div, abs_zero]
    positivity

/-- **The pointwise comparison of display (5.31).** On the event that the partition agrees on `V`
with the partition capped at `k`, the subcube pairing and the localized pairing differ by at most
`(576 d³ λ⁻² K⁴ G² Q² 3^{(4d-1)k} / 3ⁿ)^{1/2}`. -/
theorem sq_sub_envSwitchLocValue_le (hd : 0 < d) {k : ℕ} {V : TriadicCube d}
    {a : Environment d lam} (hω : CubeCapGood k V (openEdges a)) (hk : k +
        2 < V.scale) (q : Fin d → ℝ)
    {g : Vertex d → Fin d → ℝ} {G : ℝ} (hg : ∀ x i, |g x i| ≤ G) :
    (latticeEdgePairing V.toIntegerCube.vertices g
        (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q) (partitionAnchor (openEdges
            a) x)) /
          V.latticeVolume - envSwitchLocValue k V g q a) ^ 2 ≤
      576 * d ^ 3 * (lam : ℝ)⁻¹ ^ 2 * coarseGradConstant d ^ 4 * G ^ 2 * (∑ i, |q i|) ^ 2 *
        ((3 : ℝ) ^ k) ^ (4 * d - 1) / 3 ^ V.scale := by
  have hP := hω.1
  have hV := hω.resolved (by omega)
  set D := switchInterior k V with hD
  set Q := ∑ i, |q i| with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0 ⟨0, hd⟩)
  have hl : 0 < (lam : ℝ) := lam.2.1
  set K := (lam : ℝ)⁻¹ * (coarseGradConstant d ^ 2 * ((3 : ℝ) ^ k) ^ (2 * d - 1)) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK : ∀ (h : Vertex d → Fin d → ℝ) (w : CubeFun (openEdges a) V),
      cubeFieldPairing (openEdges a) V h w ^ 2 ≤ K * cubeEdgeNormSq V h * (2 * 𝓑[a, V] w w) :=
    fun h w => envFieldPairing_sq_le_of_scale_le hd hP hV (by positivity)
      (three_pow_partitionCube_scale_le hω.scale_le) h w
  obtain ⟨hu, hv⟩ := envCubeMuMinimizer_spec hd hP hV q
  have hv' : ∀ w ∈ envCubeHarmonic a V, 𝓑[a, V] w (envCubeMuMinimizer a V q) =
      cubeFieldPairing (openEdges a) V (fun _ => q) w := fun w hw => by
    rw [hv w hw, cubeCoarsePairing_eq_cubeFieldPairing_const, cubeFluxPairing_zero_slope,
      add_zero]
  obtain ⟨ul, hul, hvl⟩ :=
      exists_envCubeMuGen_variation hd hP hV (cubeRestrictField D (fun _ => q)) 0
  have hvl' : ∀ w ∈ envCubeHarmonic a V, 𝓑[a, V] w ul =
      cubeFieldPairing (openEdges a) V (cubeRestrictField D (fun _ => q)) w := fun w hw => by
    rw [hvl w hw, envFlux_zero_slope, add_zero]
  have hv0 := V.latticeVolume_pos
  have hY : envSwitchLocValue k V g q a =
      cubeFieldPairing (openEdges a) V (cubeRestrictField D g) ul / V.latticeVolume := by
    unfold envSwitchLocValue
    rw [if_pos ⟨hP, hV⟩, cubeFieldPairing_eq_envCubeMuGen hd hP hV hul hvl]
    field_simp
    rfl
  rw [← cubeFieldPairing_eq_latticeEdgePairing, hY, ← sub_div]
  have hcmp := sq_envFieldPairing_sub_le (g := g) (g' := cubeRestrictField D g)
    hu hul hv' hvl' hK0 hK
  have hqb : ∀ x i, |(fun _ : Vertex d => q) x i| ≤ Q := fun _ i => abs_le_sum_abs q i
  have h1 := cubeEdgeNormSq_le V hg
  have h2 := cubeEdgeNormSq_sub_restrictField_le V D hqb
  have h3 := cubeEdgeNormSq_sub_restrictField_le V D hg
  have h4 := (cubeEdgeNormSq_restrictField_le V D (fun _ => q)).trans (cubeEdgeNormSq_le V hqb)
  have hS : ((V.toIntegerCube.vertices \ D).card : ℝ) ≤
      2 * d * ((3 : ℝ) ^ V.scale) ^ (d - 1) * 3 ^ (k + 2) := card_sdiff_innerCube_le hk
  have hvol : V.latticeVolume = ((3 : ℝ) ^ V.scale) ^ d := rfl
  set s : ℝ := ((V.toIntegerCube.vertices \ D).card : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hb : cubeEdgeNormSq V g * cubeEdgeNormSq V ((fun _ => q) -
      cubeRestrictField D (fun _ => q)) +
      cubeEdgeNormSq V (g - cubeRestrictField D g) *
          cubeEdgeNormSq V (cubeRestrictField D (fun _ => q))
      ≤ 4 * d ^ 2 * V.latticeVolume * s * G ^ 2 * Q ^ 2 := by
    have e1 := mul_le_mul h1 h2 (cubeEdgeNormSq_nonneg _ _) (by positivity)
    have e2 := mul_le_mul h3 h4 (cubeEdgeNormSq_nonneg _ _) (by positivity)
    nlinarith
  have hc2 := hcmp.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine hc2.trans ?_
  -- the counting
  have hsv : s * ((3 : ℝ) ^ V.scale) ≤ 2 * d * V.latticeVolume * 3 ^ (k + 2) := by
    have hd1 : ((3 : ℝ) ^ V.scale) ^ (d - 1) * 3 ^ V.scale = ((3 : ℝ) ^ V.scale) ^ d := by
      rw [← pow_succ]
      congr 1
      omega
    calc s * 3 ^ V.scale ≤ 2 * d * ((3 : ℝ) ^ V.scale) ^ (d - 1) * 3 ^ (k + 2) * 3 ^ V.scale :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = 2 * d * V.latticeVolume * 3 ^ (k + 2) := by rw [hvol, ← hd1]; ring
  have hKsq : K ^ 2 = ((lam : ℝ)⁻¹ ^ 2 * (coarseGradConstant d ^ 4 * ((3 : ℝ) ^ k) ^ (2 * (2 * d -
      1)))) := by
    rw [hKdef, mul_pow, ← pow_mul]
    ring
  have hpow : ((3 : ℝ) ^ k) ^ (2 * (2 * d - 1)) * 3 ^ (k + 2) = 9 * ((3 : ℝ) ^ k) ^ (4 * d - 1) :=
      by
    rw [pow_add, show (3 : ℝ) ^ 2 = 9 by norm_num, show 4 * d - 1 = 2 * (2 * d - 1) + 1 by omega,
      pow_succ]
    ring
  have h3V : (0 : ℝ) < 3 ^ V.scale := by positivity
  rw [hKsq]
  have key : 8 * (((lam : ℝ)⁻¹ ^ 2 * (coarseGradConstant d ^ 4 * ((3 : ℝ) ^ k) ^ (2 * (2 * d -
      1))))) *
      (4 * d ^ 2 * V.latticeVolume * s * G ^ 2 * Q ^ 2) * 3 ^ V.scale ≤
      8 * (((lam : ℝ)⁻¹ ^ 2 * (coarseGradConstant d ^ 4 * ((3 : ℝ) ^ k) ^ (2 * (2 * d - 1))))) *
      (4 * d ^ 2 * V.latticeVolume * G ^ 2 * Q ^ 2) * (2 * d * V.latticeVolume * 3 ^ (k + 2)) := by
    have hA : 0 ≤ 8 * (((lam : ℝ)⁻¹ ^ 2 * (coarseGradConstant d ^ 4 * ((3 : ℝ) ^ k) ^ (2 * (2 * d -
        1))))) *
        (4 * d ^ 2 * V.latticeVolume * G ^ 2 * Q ^ 2) := by positivity
    calc _ = 8 * (((lam : ℝ)⁻¹ ^ 2 * (coarseGradConstant d ^ 4 * ((3 : ℝ) ^ k) ^ (2 * (2 * d -
        1))))) *
          (4 * d ^ 2 * V.latticeVolume * G ^ 2 * Q ^ 2) * (s * 3 ^ V.scale) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsv hA
  rw [← le_div_iff₀ h3V] at key
  refine key.trans (le_of_eq ?_)
  have e : 8 * (((lam : ℝ)⁻¹ ^ 2 * (coarseGradConstant d ^ 4 * ((3 : ℝ) ^ k) ^ (2 * (2 * d -
      1))))) *
      (4 * d ^ 2 * V.latticeVolume * G ^ 2 * Q ^ 2) * (2 * d * V.latticeVolume * 3 ^ (k + 2)) =
      64 * d ^ 3 * (lam : ℝ)⁻¹ ^ 2 * coarseGradConstant d ^ 4 * G ^ 2 * Q ^ 2 *
          V.latticeVolume ^ 2 *
        (((3 : ℝ) ^ k) ^ (2 * (2 * d - 1)) * 3 ^ (k + 2)) := by ring
  rw [e, hpow]
  field_simp
  ring

end Rigidity.Conductance
