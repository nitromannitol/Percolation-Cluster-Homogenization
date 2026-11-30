import PercolationClusterHomogenization.Proofs.Regularity.SmoothedCubeHarmonicDistInput
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictMajorant
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedDirichletApproximation
import PercolationClusterHomogenization.Proofs.Regularity.SmoothingClusterEnergyInputs
import PercolationClusterHomogenization.Proofs.Regularity.SmoothingInputRates
import PercolationClusterHomogenization.Proofs.Regularity.HarmonicDistanceRate
import PercolationClusterHomogenization.Proofs.Regularity.CoarseBoundFromEnergy

/-!
# Harmonic approximation on a cube from the smoothed Dirichlet problem
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.S2
open scoped Classical

variable {d : ℕ}

/-- With the fixed cell and reach moments, the smoothed Dirichlet solution
gives a power improvement over the oscillation at the original larger cube. -/
theorem exists_cubeHarmonicDist_le_of_smoothed_comparison (hd : 2 ≤ d)
    {σ δ E CM Kreg B κ P Areg : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hE : 0 ≤ E)
    (hCM : 0 ≤ CM) (hKreg : 0 ≤ Kreg) (hB : 0 ≤ B) (hκ : 0 < κ) (hP : 0 ≤ P) :
    SmoothedCubeHarmonicDistInput d hd σ δ E CM Kreg B κ P Areg := by
  have hd₀ : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨ε, hε, hMey⟩ := exists_parent_clusterEnergy_bounds (by omega : 1 ≤ d) Areg
  obtain ⟨Q₀, hQ₀, hMey⟩ := hMey Kreg hKreg
  let q := 1 + ε / 2
  have hq : 1 < q := by dsimp [q]; linarith
  let s := fixedSobolevExponent d
  have hs : 0 < s := by dsimp [s, fixedSobolevExponent]; positivity
  obtain ⟨H₀, hH₀, hSob⟩ := exists_cluster_moment_le_of_normalized_energy hd hB hκ
  let H := H₀ ^ (1 / s)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨A, G, hA, hG, hInputs⟩ := exists_smoothing_input_rates_of_parent_norms hd hCM hB hH
  let A₀ := 2 * (3 : ℝ) ^ d * (8 * (d : ℝ))
  let J₀ := 2 ^ q * (3 : ℝ) ^ d * Q₀
  obtain ⟨b, X, C₂, D, hb, hX, hC₂, hD, hApprox⟩ := exists_smoothed_dirichlet_approximation
    hd (q := q) hσ hδ hE hq hA (show 0 ≤ A₀ by dsimp [A₀]; positivity)
      (show 0 ≤ J₀ by dsimp [J₀]; positivity) hP hG
  let Kpart := (3 : ℝ) ^ d * CM
  have hKP : 0 ≤ Kpart := by dsimp [Kpart]; positivity
  obtain ⟨K, hK, hCoarsen⟩ := exists_cubeHarmonicDist_sq_le_fixed_moments hd hKP hKP hB hD
  let D₀ := 8 * (d : ℝ) * 3 ^ d
  let C₀ := √(K * (C₂ ^ (2 / (2 + s)) + 1)) * (√((3 : ℝ) ^ d) * √D₀)
  let α := min (b / (2 + s)) 1
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hα : 0 < α := lt_min (by positivity) one_pos
  refine ⟨α, X, C₀, hα, hX, by dsimp [C₀]; positivity, ?_⟩
  intro ω hPω C u j sc
  dsimp only
  intro hU hT
  intro hm hj hLX hcap hTU hUS hS' hin hharm hcell hnb hsc hrh hreg hden hR hRT hpart hμ hν hPoinc
  let m := j + 1
  let T : TriadicCube d := ⟨m, 0⟩
  let U : TriadicCube d := ⟨m + 1, 0⟩
  let S := crossingClusterVertices ω U
  let S' := crossingClusterVertices ω ⟨j + 3, 0⟩
  let Q := T.toIntegerCube
  let L := (3 : ℝ) ^ m
  let L' := (3 : ℝ) ^ (m + 1)
  let V := T.latticeVolume
  let V' := U.latticeVolume
  let k₀ := (m + 1) / (32 * d)
  let N := (3 : ℕ) ^ smoothingScaleIndex d m
  let B' := (cornerCube Q.corner (Q.size + N)).vertices
  let f := Rigidity.Section3.extend C u
  let Γ := clusterCubeOsc C u (j + 3)
  let M := √D₀ * Γ / L
  have hL : 0 < L := by dsimp [L]; positivity
  have hL' : 0 < L' := by dsimp [L']; positivity
  have hV : 0 ≤ V := T.latticeVolume_pos.le
  have hV' : 0 ≤ V' := U.latticeVolume_pos.le
  have hLL' : L' = 3 * L := by dsimp only [L', L]; ring
  have hvol : V' = (3 : ℝ) ^ d * V := by
    change L' ^ d = 3 ^ d * L ^ d
    rw [hLL', mul_pow]
  have hvol' : ((3 : ℝ) ^ (j + 3)) ^ d = (3 : ℝ) ^ d * V' := by
    change ((3 : ℝ) ^ ((m + 1) + 1)) ^ d = 3 ^ d * L' ^ d
    rw [pow_succ', mul_pow]
  have hΓ : 0 ≤ Γ := clusterCubeOsc_nonneg C u _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hDcover : (3 : ℝ) ^ d ≤ D₀ :=
    le_mul_of_one_le_left (by positivity) (by linarith [hdR])
  obtain ⟨a, ha⟩ := exists_clusterCubeL2_eq_clusterCubeOsc C u (j + 3)
  have hnorm : (∑ x ∈ S', (f x - a) ^ 2) ≤ V' * L ^ 2 * M ^ 2 := by
    have h := sum_sq_sub_const_le_clusterCubeL2_sq (ω := ω) f a
      (m := j + 3) (n := j + 3) Finset.Subset.rfl
    rw [hvol', ha] at h
    refine h.trans ?_
    have he : V' * L ^ 2 * M ^ 2 = D₀ * V' * Γ ^ 2 := by
      dsimp only [M]
      rw [div_pow, mul_pow, Real.sq_sqrt hD₀]
      field_simp [hL.ne']; try ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hDcover (show 0 ≤ V' * Γ ^ 2 by positivity)]
  have hnormU : (∑ x ∈ S, (f x - a) ^ 2) ≤ V' * (L' * M) ^ 2 := by
    have hmon := Finset.sum_le_sum_of_subset_of_nonneg hUS (fun x _ _ => sq_nonneg (f x - a))
    refine hmon.trans (hnorm.trans ?_)
    rw [hLL', mul_pow, mul_pow]
    linarith only [show 0 ≤ V' * L ^ 2 * M ^ 2 by positivity]
  have hgradU : ∑ x ∈ S, gradNormIn (openGraph ω) S f x ^ 2 ≤ V' * M ^ 2 := by
    have hg := sum_gradNormIn_sq_le_of_cube_caccioppoli C u (m := j + 2) le_rfl hUS hS' hin hharm a
    dsimp only at hg
    rw [ha, hvol'] at hg
    refine hg.trans_eq ?_
    change 8 * (d : ℝ) * ((3 : ℝ) ^ d * V') * (Γ / L) ^ 2 = _
    dsimp only [M, D₀]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hgradT : (∑ x ∈ crossingClusterVertices ω T,
      gradNormIn (openGraph ω) (crossingClusterVertices ω T) f x ^ 2) ≤ V * ((√((3 : ℝ) ^ d)) * M) ^ 2 := by
    have hg' : (∑ x ∈ crossingClusterVertices ω T,
        gradNormIn (openGraph ω) (crossingClusterVertices ω T) f x ^ 2) ≤
        ∑ x ∈ S, gradNormIn (openGraph ω) S f x ^ 2 := by
      exact (Finset.sum_le_sum fun x _ => gradNormIn_sq_le_of_subset (openGraph ω) hTU f x).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hTU (fun _ _ _ => sq_nonneg _))
    refine (hg'.trans hgradU).trans_eq ?_
    rw [hvol, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hM' : 0 ≤ √((3 : ℝ) ^ d) * M := by positivity
  have hNle : N ≤ (3 : ℕ) ^ j := by
    apply Nat.pow_le_pow_right (by norm_num)
    have h := (smoothingScaleIndex_bounds hd hm).2.1
    change smoothingScaleIndex d (j + 1) + 1 ≤ j + 1 at h
    change smoothingScaleIndex d (j + 1) ≤ j
    omega
  have hB' := enlarged_origin_subset_innerCube (d := d) hNle
  obtain ⟨hinc, hqmom⟩ := hMey ω C u j sc B' a M hB' hS' hin hharm hcell hnb hsc
    (fun k y hk _ => hrh k y hk) hreg hM hnorm
  have hener := cube_energy_inputs_of_parent_moments (m := m) (q := q)
    (zero_le_one.trans hq.le) hTU hUS hinc hqmom
  have hreach₂ : (∑ z ∈ S, ((3 : ℝ) ^
      (partitionCoarseData hd₀ hPω U hU).reachScale z) ^ (2 * d)) ≤ B * V' := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans hR
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
      (Nat.le_mul_of_pos_right _ (by omega : 0 < d + 2))
  have hnormHi := hSob ω hPω U hU f a (L' * M) (by positivity) hden hR (by
    rw [mul_div_cancel_left₀ _ hL'.ne']; exact hgradU) hnormU
  have hnormHi' : ∑ x ∈ S, |f x - a| ^ s ≤ V' * (H * L' * M) ^ s := by
    refine hnormHi.trans_eq ?_
    change H₀ * V' * (L' * M) ^ s = V' * (H * L' * M) ^ s
    rw [show H * L' * M = H * (L' * M) by ring, Real.mul_rpow hH (by positivity)]
    dsimp only [H]
    rw [← Real.rpow_mul hH₀, one_div_mul_cancel hs.ne', Real.rpow_one]
    ring
  obtain ⟨hDatum, hMismatch⟩ := hInputs ω hPω m hU f M a hm hM hTU hpart hreach₂ hgradU hnormHi'
  have hTsup (x : Vertex d) (hx : x ∈ crossingClusterVertices ω T) : x ∈ C.supp :=
    hS' x (hUS (hTU hx))
  have hUsup (x : Vertex d) (hx : x ∈ S) : x ∈ C.supp := hS' x (hUS hx)
  have hharmT := extend_mem_cubeHarmonic C hTsup (fun x hx hxT _ =>
    hharm x hx (mem_cubeFinset_mono (by dsimp [m]; omega) (mem_cubeFinset_of_mem_crossingClusterVertices hxT)))
  have hharmU := extend_mem_cubeHarmonic C hUsup (fun x hx hxU _ =>
    hharm x hx (mem_cubeFinset_mono (by dsimp [m]; omega) (mem_cubeFinset_of_mem_crossingClusterVertices hxU)))
  obtain ⟨w, hw, hwE, hwD⟩ := hApprox ω hPω m hU hT f M hm hLX hM hcap hTU hharmU hharmT
    hμ hν hPoinc hDatum hener.1 hener.2 hMismatch
  let i := j - 2
  have hi : d ≤ i := by dsimp [i]; omega
  have hij : i + 2 = j := by dsimp [i]; omega
  have hiT : i + 3 = m := by dsimp [i, m]; omega
  have hcap' : ∀ x ∈ triadicCubeFinset d j 0, (partitionCube ω x).scale ≤ i := by
    intro x hx
    have hxU : x ∈ triadicCubeFinset d (j + 2) 0 := mem_cubeFinset_mono (by omega) hx
    have hC := hcap x (mem_cubeFinset_iff_vertices.1 hxU)
    have hn : k₀ * (32 * d) ≤ m + 1 := Nat.div_mul_le_self _ _
    have hN : k₀ * 32 ≤ j + 2 :=
      (Nat.mul_le_mul_left k₀ (show 32 ≤ 32 * d by omega)).trans hn
    exact hC.trans (show k₀ ≤ i by dsimp only [i]; omega)
  have hpartSub : triadicCubeFinset d j 0 ⊆ U.toIntegerCube.vertices := by
    intro x hx
    have hxU : x ∈ triadicCubeFinset d (j + 2) 0 := mem_cubeFinset_mono (by omega) hx
    exact (U.mem_toIntegerCube_vertices x).2 (mem_cubeFinset_iff_vertices.1 hxU)
  have hpart₁ := sum_partition_pow_le_of_datum_moment hpartSub (a := 4 * d * d)
    (by dsimp [datumPartitionMomentOrder]; nlinarith) hpart
  have hpart₂ := sum_partition_pow_le_of_datum_moment hpartSub (a := 2)
    (by dsimp [datumPartitionMomentOrder]; omega) hpart
  change _ ≤ CM * V' at hpart₁ hpart₂
  rw [hvol] at hpart₁ hpart₂
  let G' := √((3 : ℝ) ^ d)
  let M' := G' * M
  let H' := √C₂ * L ^ (-(b / 2))
  have hH' : 0 ≤ H' := by dsimp [H']; positivity
  have hHrate : H' ^ 2 = C₂ * L ^ (-b) := by
    dsimp only [H']
    rw [mul_pow, Real.sq_sqrt hC₂, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le]
    congr 2
    push_cast
    ring
  have hcoeft : M ^ 2 ≤ M' ^ 2 := by
    dsimp only [M', G']
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
  have hE' : innerEdgeEnergy (constCond fun _ => (1 : ℝ)) Q w ≤ V * D * M' ^ 2 := by
    refine hwE.trans ?_
    change D * (V * M ^ 2) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hcoeft (show 0 ≤ V * D by positivity)]
  have hsq' : (∑ x ∈ crossingClusterVertices ω T, (f x - w x) ^ 2) ≤ V * (L * M' * H') ^ 2 := by
    refine hwD.trans ?_
    change C₂ * (L ^ 2 * (V * M ^ 2)) * L ^ (-b) ≤ _
    rw [mul_pow, mul_pow, hHrate]
    linarith only [mul_le_mul_of_nonneg_left hcoeft (show 0 ≤ V * L ^ 2 * C₂ * L ^ (-b) by positivity)]
  have hCo := hCoarsen ω hPω C u i hi
    (by rwa [hiT]) w (by rwa [hiT]) (by rwa [hij]) hM' hH'
  try dsimp only at hCo
  simp only [hiT, hij] at hCo
  have hKvol : CM * ((3 : ℝ) ^ d * V) = Kpart * V := by
    dsimp only [Kpart]
    ring
  have hCo' := hCo hRT (hpart₁.trans_eq hKvol) (hpart₂.trans_eq hKvol) hgradT hE' hsq'
  have hpow := le_mul_rpow_neg_of_sq_coarsening_bound (show 1 ≤ L by exact one_le_pow₀ (by norm_num))
    hM' hH' hC₂ hK (show 0 < 2 + s by positivity) hHrate.le hCo'
  change _ ≤ √(K * (C₂ ^ (2 / (2 + s)) + 1)) * (L * M') * L ^ (-α) at hpow
  have hl : (3 : ℝ) ^ j ≤ L := pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega)
  have hh := Real.rpow_le_rpow_of_nonpos (show 0 < (3 : ℝ) ^ j by positivity) hl
    (neg_nonpos.2 hα.le)
  refine hpow.trans ?_
  have he : L * M' = G' * (√D₀ * Γ) := by
    dsimp only [M', M]
    field_simp [hL.ne']; try ring
  rw [he]
  have hdco := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ √(K * (C₂ ^ (2 / (2 + s)) + 1)) * (G' * (√D₀ * Γ)) by positivity)
  refine hdco.trans_eq ?_
  change _ = C₀ / ((3 : ℝ) ^ j) ^ α * Γ
  rw [Real.rpow_neg (by positivity : 0 ≤ (3 : ℝ) ^ j)]
  dsimp only [C₀, G']
  ring

end Rigidity.Proofs.Regularity
