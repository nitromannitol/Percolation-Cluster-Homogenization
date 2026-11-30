import PercolationClusterHomogenization.Proofs.Regularity.SmoothingStochasticInputs
import PercolationClusterHomogenization.Proofs.Regularity.ResolvedClusterCubes
import PercolationClusterHomogenization.Proofs.Regularity.SmoothedCubeHarmonicDistInput
import PercolationClusterHomogenization.Proofs.Regularity.CoarseBoundFromEnergy
import PercolationClusterHomogenization.Proofs.Regularity.HarmonicApproximationCubesHalfPower
import PercolationClusterHomogenization.Proofs.Dirichlet.ReachMomentErrorChain

/-!
# Harmonic approximation above a scale with a dimension-only exponent
-/

namespace Rigidity.Proofs.Regularity

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.S2
open scoped Classical ENNReal Matrix

variable {d : ℕ}

/-- The fixed datum moment cap resolves every sufficiently large origin cube
with two scales of room for the crossing-cluster inclusions. -/
private theorem datum_cap_with_room {d m : ℕ} (hd : 2 ≤ d) (hm : 16 ≤ m) :
    m / (32 * d) + 2 ≤ m := by
  have h := Nat.div_mul_le_self m (32 * d)
  have h' := (Nat.mul_le_mul_left (m / (32 * d)) (show 32 ≤ 32 * d by omega)).trans h
  omega

set_option maxHeartbeats 400000 in
/-- The smoothed comparison and fixed-moment bounds give the harmonic
approximation needed for all orders of mesoscopic regularity. -/
theorem exists_cubeHarmonicApproximation_half_power_of_smoothed_comparison [NeZero d]
    (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hcomparison : ∀ {σ δ E CM Kreg B κ P Areg : ℝ},
      0 < σ → 0 < δ → 0 ≤ E → 0 ≤ CM → 0 ≤ Kreg →
      0 ≤ B → 0 < κ → 0 ≤ P →
      SmoothedCubeHarmonicDistInput d hd σ δ E CM Kreg B κ P Areg) :
    ∃ Θ A α K : ℝ, 0 < Θ ∧ 2 ≤ A ∧ 0 < α ∧ 0 ≤ K ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧
        IsOsBond d p X (smoothingInputExponent d) Θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          CubeHarmonicApproximationAtHalfPower (uniqueInfiniteComponent h) A α K (X ω) := by
  have hd₀ : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨σ, δ, E, CM, Areg, Kr, Ktile, θ, hσ, hσhom, hδ, hE, hCM, hKr, hKtile, hθ,
    sc, X, hXm, -, hXos, hInputs⟩ := exists_smoothing_stochastic_inputs hd hpc hp1
  let κ := theta d p / 2
  let κ' := κ / (3 : ℝ) ^ d
  have hκ : 0 < κ := by dsimp [κ]; exact div_pos (theta_pos_of_criticalProbability_lt d p hpc) (by norm_num)
  have hκ' : 0 < κ' := by dsimp [κ']; positivity
  obtain ⟨P, hP, hPoinc⟩ := exists_cube_sum_sq_le_of_eq_zero_normalized_reach hd hKtile.le
  obtain ⟨α, Xd, C₁, hα, hXd, hC₁, hDist⟩ :=
    hcomparison (Areg := Areg) hσ hδ hE.le hCM.le hKr hKr hκ' hP
  obtain ⟨K₂, hK₂, hComp⟩ := exists_clusterCubeComparison_half_power hd₀
  obtain ⟨K₃, hK₃, hBound⟩ := exists_cubeL2_coarse_le_of_cube_caccioppoli hd hKr hκ' hCM.le
  let L := 3 * √(d : ℝ)
  have hL : 1 ≤ L := by
    have h := Real.sqrt_le_sqrt hdR
    rw [Real.sqrt_one] at h
    dsimp [L]
    linarith
  have hLd : √(d : ℝ) ≤ L := by dsimp [L]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  let A := 118098 * L
  let K := cubeApproxConstHalf d L K₂ K₃
  let H := max Xd (max ((3 : ℝ) ^ 16) ((3 : ℝ) ^ (d + 2)))
  let W := cubeScaleHalf d A L C₁ K₂ α
  let Y₀ (ω : Configuration d) := max (X ω) H
  let Y (ω : Configuration d) := max (Y₀ ω) W
  let s := smoothingInputExponent d
  have hs := smoothingInputExponent_pos hd
  have hH : 1 ≤ H := hXd.trans (le_max_left _ _)
  have hW : 0 < W := by
    dsimp only [W, cubeScaleHalf]
    exact (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < d)).trans_le
      ((le_max_left _ _).trans (le_max_right _ _))
  have hK : 0 ≤ K := by
    dsimp only [K, cubeApproxConstHalf]
    exact (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hH₀ := zero_lt_one.trans_le hH
  have hY₀m : Measurable Y₀ := hXm.max measurable_const
  have hY₀os := IsOsBond.max hs hθ (by positivity) hXm measurable_const hXos
    (isOsBond_const (p := p) (d := d) hH₀ hs)
  have hYos := IsOsBond.max hs (by positivity) (by positivity) hY₀m measurable_const hY₀os
    (isOsBond_const (p := p) (d := d) hW hs)
  refine ⟨_, A, α / 2, K, by positivity, by dsimp [A]; linarith, by positivity, hK, Y,
    hY₀m.max measurable_const, fun ω => hH.trans ((le_max_right _ _).trans (le_max_left _ _)), hYos, ?_⟩
  filter_upwards [hInputs] with ω hInput
  intro h
  let C := uniqueInfiniteComponent h
  have hinf : C.supp.Infinite := uniqueInfiniteComponent_infinite h
  obtain ⟨hPω, ⟨hcell, hnb, hrh⟩, hden, hAll⟩ := hInput
  have hY1 : 1 ≤ Y₀ ω := hH.trans (le_max_right _ _)
  have hXY : X ω ≤ Y₀ ω := le_max_left _ _
  have h16 (m : ℕ) (hm : Y₀ ω ≤ (3 : ℝ) ^ m) : 16 ≤ m :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  have hd2 (m : ℕ) (hm : Y₀ ω ≤ (3 : ℝ) ^ m) : d + 2 ≤ m :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  have hcap (m : ℕ) (hm : Y₀ ω ≤ (3 : ℝ) ^ m) :
      ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ m / (32 * d) :=
    fun x hx => partition_scale_le_div_of_datum_cap hd ((hAll m (hXY.trans hm)).2.1.2 x hx)
  have hcap' (m : ℕ) (hm : Y₀ ω ≤ (3 : ℝ) ^ m) :
      ∀ x ∈ triadicCubeFinset d m 0, (partitionCube ω x).scale + 2 ≤ m :=
    fun x hx => (Nat.add_le_add_right (hcap m hm x (mem_cubeFinset_iff_vertices.1 hx)) 2).trans
      (datum_cap_with_room hd (h16 m hm))
  have hsub (m : ℕ) (hm : Y₀ ω ≤ (3 : ℝ) ^ m) :
      ∀ x ∈ crossingClusterVertices ω ⟨m, 0⟩, x ∈ C.supp := by
    have hdens : ClusterCubeDensity C 0 (√(d : ℝ)) ((3 : ℝ) ^ m) κ := by
      intro n j hn hj
      exact hden h n j (hXY.trans (hm.trans hn)) hj
    exact (origin_cluster_inclusions_of_cap hd₀ hPω C hinf hκ hdens
      (fun n hn => hcap' n (hm.trans (pow_le_pow_right₀ (by norm_num) hn)))).2.1 m le_rfl
  have hgeo (m : ℕ) (r : ℝ) (hr : Y₀ ω ≤ r) (hm : 2 * r ≤ (3 : ℝ) ^ m) (x : C)
      (hx : dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) < r) :
      x.val ∈ crossingClusterVertices ω ⟨m + 1, 0⟩ := by
    have hm' : Y₀ ω ≤ (3 : ℝ) ^ m := by linarith
    exact mem_crossingClusterVertices_succ hd₀ hPω C hinf (hcap' m hm')
      (mem_cubeFinset_of_dist_lt (by linarith)) x.2
  refine cubeHarmonicApproximationAt_of_cubeEstimates_half_power hL hLd hC₁ hK₂ hK₃ hα
    C hY1 hsub hgeo ?_
  intro R u hu j hj hjR
  have hj₀ := h16 j hj
  have hj₂ := hd2 j hj
  have hle (m : ℕ) (hm : j ≤ m) : Y₀ ω ≤ (3 : ℝ) ^ m := hj.trans (pow_le_pow_right₀ (by norm_num) hm)
  have hjX : X ω ≤ (3 : ℝ) ^ j := hXY.trans hj
  have hden' : ClusterCubeDensity C 0 (√(d : ℝ)) ((3 : ℝ) ^ j) κ := by
    intro n i hn hi
    exact hden h n i (hjX.trans hn) hi
  obtain ⟨hres, hsupp, hsucc, hnest⟩ := origin_cluster_inclusions_of_cap hd₀ hPω C hinf hκ hden'
    (fun m hm => hcap' m (hle m hm))
  let T : TriadicCube d := ⟨j + 1, 0⟩
  let U : TriadicCube d := ⟨j + 2, 0⟩
  have hresT : PartitionResolved ω T := hres (j + 1) (by omega)
  have hresU : PartitionResolved ω U := hres (j + 2) (by omega)
  have hT := hAll (j + 1) (hXY.trans (hle _ (by omega)))
  have hU := hAll (j + 2) (hXY.trans (hle _ (by omega)))
  have hreach (m : ℕ) (hm : j ≤ m) :
      ∑ z ∈ crossingClusterVertices ω ⟨m, 0⟩,
        ((3 : ℝ) ^ (partitionCoarseData hd₀ hPω ⟨m, 0⟩ (hres m hm)).reachScale z) ^ rhReachExp d ≤
        Kr * ((3 : ℝ) ^ m) ^ d := by
    have hreg := (hAll m (hXY.trans (hle m hm))).2.2.1
    have hτ : (0 : ℝ) < rhReachExp d := by
      dsimp only [rhReachExp]
      positivity
    have hfin x hx := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hreg.2.2.2 x hx)
    have h := sum_reachScale_rpow_le_of_reach hd₀ hPω (hres m hm) hτ hfin
      (by simpa only [Nat.ceil_natCast] using hreg.2.2.1) hKr
    simpa only [Real.rpow_natCast] using h
  have hwide : √(d : ℝ) * 3 ^ (j + 1 + 3) ≤ R := by
    change _ ≤ _ at hjR
    dsimp only [L] at hjR
    rw [show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ]
    linarith only [hjR]
  have hharm' := harm_on_cube_of_isHarmonicInBall hd₀ hu hwide
  have hharm (x : Vertex d) (hx : x ∈ C.supp) (hx' : x ∈ triadicCubeFinset d (j + 3) 0) :=
    hharm' x hx (mem_cubeFinset_mono (by omega) hx')
  have hin : ∀ x, x ∈ C.supp → (∀ i, 2 * |x i| < 17 * 3 ^ j) →
        x ∈ crossingClusterVertices ω ⟨j + 3, 0⟩ := by
    intro x hx hx'
    apply mem_crossingClusterVertices_inner_cube hd₀ hPω C hinf _ hx hx'
    intro y hy
    have hsz := hcap (j + 3) (hle _ (by omega)) y (mem_cubeFinset_iff_vertices.1 hy)
    have hdiv := Nat.div_mul_le_self (j + 3) (32 * d)
    have hd' := (Nat.mul_le_mul_left ((j + 3) / (32 * d)) (show 32 ≤ 32 * d by omega)).trans hdiv
    omega
  have hcardU : κ' * U.latticeVolume ≤ (crossingClusterVertices ω U).card := by
    have h := crossingClusterVertices_card_lower_of_origin_density hd₀ C hden'
      (m := j + 1) (pow_le_pow_right₀ (by norm_num) (by omega)) (hsucc (j + 1) (by omega))
    refine h.trans' (le_of_eq ?_)
    dsimp only [κ', U, TriadicCube.latticeVolume]
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ, mul_pow, Nat.mul_comm d (j + 1), pow_mul]
    field_simp
  have hscU (x : Vertex d) (hx : x ∈ U.toIntegerCube.vertices) : sc ω x ≤ j := by
    have hx' : x ∈ cube (j + 2) (0 : Vertex d) := by rwa [cube_zero_eq_vertices]
    have h := two_mul_le_of_three_pow_le_rpow_half' (hU.2.2.1.2.1 x hx')
    omega
  have hregU : (∑ x ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ sc ω x) ^ (2 * d : ℕ)) ≤
      Kr * U.latticeVolume := by
    rw [show U.toIntegerCube.vertices = cube (j + 2) (0 : Vertex d) from
      (cube_zero_eq_vertices (d := d) (j + 2)).symm]
    refine (Finset.sum_le_sum fun x _ => ?_).trans (hU.2.2.1.1.trans_eq (by rw [card_cube]; rfl))
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
      (Nat.le_mul_of_pos_right _ (by omega : 0 < d + 2))
  let k := (j + 1 + 7) / 8
  have hPT (V : TriadicCube d) (hV : V = T ∨ (V.scale = k ∧ V.vertices ⊆ T.vertices)) :
      ∀ g : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices ω V ∧ V.IsLatticeInterior x) → g x = 0) →
      ∑ x ∈ crossingClusterVertices ω V, g x ^ 2 ≤
        (P * ((3 : ℝ) ^ V.scale) ^ 2) * ∑ z ∈ crossingClusterVertices ω V, ∑ i : Fin d,
          (if z + unit i ∈ crossingClusterVertices ω V ∧ (openGraph ω).Adj z (z + unit i) then
            (g (z + unit i) - g z) ^ 2 else 0) := by
    rcases hV with rfl | ⟨hVk, hVT⟩
    · exact hPoinc ω hPω T hresT
        (sum_partitionReach_pow_le_of_subcubesAt ω (by dsimp [k, T]; omega) hKtile.le hT.2.2.2)
    · have hmem := mem_subcubesAt_of_subset_general hVk hVT
      have hcapV : PartitionResolved ω V := by
        intro x hx
        have hc := hcap (j + 2) (hle _ (by omega)) x
          (T.vertices_subset_parent (hVT hx))
        rw [hVk]
        have hk₀ := (datum_cap_and_tile_geometry hd (show 16 ≤ j + 1 by omega)).1
        change 2 * ((j + 2) / (32 * d)) ≤ (j + 1 + 7) / 8 at hk₀
        exact hc.trans (by dsimp [k]; omega)
      exact hPoinc ω hPω V hcapV (hT.2.2.2 V hmem)
  have hμ (V : TriadicCube d) (hVk : V.scale = (j + 1 + 8) / 8) (hVU : V.vertices ⊆ U.vertices)
      (ξ : Fin d → ℝ) :
      |(∑ i, ξ i ^ 2 / σ) / 2 + cubeMu ω V ξ| ≤
        (E * ((3 : ℝ) ^ (j + 1)) ^ (-δ)) * ∑ i, ξ i ^ 2 := by
    have hm := (hU.1 V (by omega) hVU ξ 0).1
    rw [hσhom, smul_one_inv_mulVec_eq hσ.ne', add_comm (cubeMu ω V ξ)] at hm
    refine hm.trans ?_
    have hpow := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 3 ^ (j + 1) by positivity)
      (show (3 : ℝ) ^ (j + 1) ≤ 3 ^ (j + 2) by exact pow_le_pow_right₀ (by norm_num) (by omega))
      (neg_nonpos.2 hδ.le)
    linarith only [mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ E * (∑ i, ξ i ^ 2) by positivity)]
  have hν (V : TriadicCube d) (hVk : V.scale = k) (hVT : V.vertices ⊆ T.vertices) (ξ : Fin d → ℝ) :
      |cubeNu ω V ξ - σ * (∑ i, ξ i ^ 2) / 2| ≤
        (E * ((3 : ℝ) ^ (j + 1)) ^ (-δ)) * ∑ i, ξ i ^ 2 := by
    have hn := (hT.1 V hVk hVT 0 ξ).2
    rw [hσhom, smul_one_mulVec_eq] at hn
    exact hn.trans_eq (by ring)
  have hXdim : Xd ≤ (3 : ℝ) ^ (j + 1) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hle _ (by omega)))
  have hD := hDist ω hPω C u j (sc ω) hresU hresT (by omega) hj₂ hXdim
    (hcap (j + 2) (hle _ (by omega))) (hnest _ _ (by omega) (by omega))
    (hnest _ _ (by omega) (by omega)) (hsupp _ (by omega)) hin hharm hcell hnb hscU hrh
    hregU hcardU (hreach _ (by omega)) (hreach _ (by omega)) hU.2.1.1 hμ hν hPT
  have hcomp := hComp ω hPω C u j (j / (32 * d)) (hres j le_rfl)
    (datum_cap_and_tile_geometry hd hj₀).2.2.2.2 (hcap j hj)
    (hnest _ _ le_rfl (by omega)) (hsupp _ (by omega)) hin hharm
  have hpartJ : triadicCubeFinset d j 0 ⊆ U.toIntegerCube.vertices := by
    intro x hx
    exact (U.mem_toIntegerCube_vertices x).2 (mem_cubeFinset_iff_vertices.1
      (mem_cubeFinset_mono (by omega) hx))
  have hmomJ := sum_partition_pow_le_of_datum_moment hpartJ (a := 2 * d ^ 2)
    (by dsimp [datumPartitionMomentOrder]; omega) hU.2.1.1
  exact ⟨hD, hcomp, fun a => hBound ω hPω C u j a hresU
    (hnest _ _ (by omega) (by omega)) (hsupp _ (by omega)) hin hharm hcardU (hreach _ (by omega)) hmomJ⟩

end Rigidity.Proofs.Regularity
