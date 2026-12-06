import PercolationClusterHomogenization.Proofs.Regularity.GeneralCoarseComparison
import PercolationClusterHomogenization.Proofs.Conductance.GradNormBoundEnv

/-!
# The comparison (7.8) of a harmonic function with its coarsening on triadic cubes, with
conductances

The weighted version of `Proofs/Regularity/GeneralCoarseComparison.lean` (Armstrong and Dario, proof
of Lemma 7.1, Step 3) for conductances in `{0} ∪ [λ, 1]`: for `u` harmonic for `∇·a∇` on the
infinite cluster `C` of the open edges of the environment `a`, with the harmonicity stated as
`envLaplacian a (extend C u) x = 0` as in `GradNormBoundEnv.lean`,
`|□_j|^{-1/2} ‖u - [u]_𝒫‖_{L²(C_*(□_j))}
  ≤ K 3^{-j} inf_c |□_{j+3}|^{-1/2} ‖u - c‖_{L²(C_*(□_{j+3}))}`.

The steps that do not involve the conductances are the unit ones at `ω = openEdges a` and are used
as they are: Lemma 3.2 for the partition into good cubes
(`partition_sum_abs_sub_coarseAnchor_rpow_le`),
the Hölder step (`holder_meyers_bound_of_factor`), the moments of the reach scales
(`sum_reachScale_rpow_le_of_reach`), the scales of the partition cubes
(`cubePartitionSizeScale_holds`), and the Meyers estimate, which is stated for the energy
`clusterEnergy` of the open graph (it does not involve the conductances). The two statements below
are the unit statements with the Caccioppoli inequality `caccioppoli_env`, whose constant carries
`λ⁻¹`: `8 d / (3^{j+1})²` becomes `8 d / (λ (3^{j+1})²)`, and `(8 d 9^d)^{1/2}` becomes
`(8 d 9^d / λ)^{1/2}` in `coarseComparison_on_cube_env`.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open Rigidity.Proofs.Regularity
open scoped Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The Caccioppoli step**: the energy of `u` on `□_{j+1}`, counted with the edges inside the
crossing cluster of `□_{j+2}`, is at most `8 d λ⁻¹ 3^{-2(j+1)} ∑_{C_*(□_{j+3})} (u - c)²`
    (`caccioppoli_env`: the unit constant
`8 d 3^{-2(j+1)}` divided by `λ`). -/
theorem energy_enl_le_caccioppoli_cube_env (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (u : C → ℝ) {j : ℕ}
    (h2C : ∀ x ∈ crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩, x ∈ C.supp)
    (hU3 : ∀ x ∈ triadicCubeFinset d (j + 2) 0, x ∈ C.supp →
      x ∈ crossingClusterVertices (openEdges a) ⟨j + 3, 0⟩)
    (hharm : ∀ (x : Vertex d) (_ : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      envLaplacian a (Rigidity.Section3.extend C u) x = 0) (c : ℝ) :
    ∑ z ∈ enl 1 j (0 : Vertex d), clusterEnergy (openEdges a) (crossingClusterVertices (openEdges
        a) ⟨j + 2, 0⟩)
        (Rigidity.Section3.extend C u) z ≤
      8 * d / ((lam : ℝ) * ((3 : ℝ) ^ (j + 1)) ^ 2) * ∑ x ∈ crossingClusterVertices (openEdges a)
          ⟨j + 3, 0⟩,
        (Rigidity.Section3.extend C u x - c) ^ 2 := by
  have hl : (0 : ℝ) < lam := lam.2.1
  set f := Rigidity.Section3.extend C u with hfdef
  set S₂ := crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩ with hS₂
  set U := (triadicCubeFinset d (j + 2) 0).filter (· ∈ C.supp) with hUdef
  set V' := (triadicCubeFinset d (j + 1) 0).filter (· ∈ C.supp) with hV'def
  have hS₂U : S₂ ⊆ U := fun x hx => Finset.mem_filter.2
    ⟨mem_cubeFinset_of_mem_crossingClusterVertices hx, h2C x hx⟩
  have hV'U : V' ⊆ U := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨mem_cubeFinset_mono (by omega) hx1, hx2⟩
  -- the energy on `□_{j+1}` against the energy in `U`
  have hE : ∑ z ∈ enl 1 j (0 : Vertex d), clusterEnergy (openEdges a) S₂ f z ≤
      ∑ z ∈ V', clusterGradSq (openEdges a) U f z := by
    calc ∑ z ∈ enl 1 j (0 : Vertex d), clusterEnergy (openEdges a) S₂ f z
        = ∑ z ∈ (enl 1 j (0 : Vertex d)).filter (· ∈ S₂), clusterGradSq (openEdges a) S₂ f z := by
          rw [Finset.sum_filter]; rfl
      _ ≤ ∑ z ∈ (enl 1 j (0 : Vertex d)).filter (· ∈ S₂), clusterGradSq (openEdges a) U f z :=
          Finset.sum_le_sum fun z _ => clusterGradSq_le_of_subset hS₂U f z
      _ ≤ ∑ z ∈ V', clusterGradSq (openEdges a) U f z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
            fun _ _ _ => clusterGradSq_nonneg _ _ _ _
          obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
          rw [enl_one_zero_eq_cube_succ] at hz1
          exact Finset.mem_filter.2 ⟨mem_cubeFinset_of_mem_cube_zero hz1, h2C z hz2⟩
  -- the Caccioppoli inequality on `U` from `V'`
  have hr : (0 : ℝ) < 3 ^ (j + 1) := by positivity
  have hdist : ∀ x ∈ V', ∀ z ∈ U, (∃ y, (openGraph (openEdges a)).Adj z y ∧ y ∉ U) →
      (3 : ℝ) ^ (j + 1) ≤ (Rigidity.Proofs.Cluster.supDist x z : ℝ) := by
    rintro x hx z hz ⟨y, hzy, hyU⟩
    obtain ⟨hx1, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hz2 hzy
    have hy2 : y ∉ triadicCubeFinset d (j + 2) 0 := fun h => hyU (Finset.mem_filter.2 ⟨h, hyC⟩)
    rw [mem_cubeFinset_iff_int] at hy2
    push Not at hy2
    obtain ⟨k, hk⟩ := hy2
    have hzk := Rigidity.Proofs.S3.abs_coord_sub_le_one_of_adj (openGraph_le (openEdges a) hzy) k
    have hxk := (mem_cubeFinset_iff_int.1 hx1) k
    have hzk2 := (mem_cubeFinset_iff_int.1 hz1) k
    have hle : (x k - z k).natAbs ≤ Rigidity.Proofs.Cluster.supDist x z :=
      Finset.le_sup (f := fun i => (x i - z i).natAbs) (Finset.mem_univ k)
    have hcast : ((3 : ℤ) ^ (j + 1) : ℤ) ≤ ((x k - z k).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      have h3 : (3 : ℤ) ^ (j + 2) = 3 * 3 ^ (j + 1) := by ring
      have hab := abs_sub_abs_le_abs_sub (z k) (x k)
      have hyz := abs_sub_abs_le_abs_sub (y k) (z k)
      rw [abs_sub_comm (z k) (x k)] at hab
      have hodd := Rigidity.Proofs.Cluster.two_mul_halfSide_add_one (j + 2)
      generalize |x k| = ax at hxk hab
      generalize |z k| = b at hzk2 hab hyz
      generalize |y k| = c at hk hyz
      generalize |x k - z k| = e at hab ⊢
      generalize |y k - z k| = g at hzk hyz
      generalize (3 : ℤ) ^ (j + 1) = t at h3 hxk ⊢
      generalize (3 : ℤ) ^ (j + 2) = t2 at h3 hk hzk2 hodd
      omega
    have : ((3 : ℤ) ^ (j + 1) : ℤ) ≤ (Rigidity.Proofs.Cluster.supDist x z : ℤ) := hcast.trans (by
        exact_mod_cast hle)
    exact_mod_cast this
  have hu : ∀ x ∈ U, (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ U) →
      envLaplacian a (fun y => f y - c) x = 0 := by
    intro x hx _
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    rw [envLaplacian_sub_const]
    exact hharm x hx2 (mem_cubeFinset_mono (by omega) hx1)
  have hcac := caccioppoli_env a U V' hV'U hr hdist (fun y => f y - c) hu
  have e1 : ∑ x ∈ V', clusterGradSq (openEdges a) U (fun y => f y - c) x =
      ∑ x ∈ V', clusterGradSq (openEdges a) U f x :=
    Finset.sum_congr rfl fun x _ => clusterGradSq_sub_const_eq U f c x
  rw [e1] at hcac
  have hsumU : ∑ x ∈ U.filter (fun x => ¬ (x ∈ V' ∧
      ∀ y, (nearestNeighborGraph d).Adj x y → y ∈ V')), (f x - c) ^ 2 ≤
      ∑ x ∈ crossingClusterVertices (openEdges a) ⟨j + 3, 0⟩, (f x - c) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨hxU, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hxU
    exact hU3 x hx1 hx2
  calc _ ≤ ∑ z ∈ V', clusterGradSq (openEdges a) U f z := hE
    _ ≤ _ := hcac
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumU (by positivity)

/-- **The comparison (7.8) in `L²` on one cube** (Armstrong–Dario, proof of Lemma 7.1, Step 3, in
dimension `d`): from Lemma 3.2 with the reach scales, the Hölder inequality with the moments of
the reach scales, the Meyers estimate `hM` on `□_j` for `u` on the crossing cluster of `□_{j+2}`,
and the Caccioppoli inequality on `𝒞 ∩ □_{j+2}` (`caccioppoli_env`). The unit constant
`(8 d 9^d)^{1/2}` is replaced by `(8 d 9^d / λ)^{1/2}`, the factor `λ⁻¹` of `caccioppoli_env`; the
Meyers constant `C_M` and the moment constant `K_ρ` are hypotheses, as in the unit statement. -/
theorem coarseComparison_on_cube_env (a : Environment d lam) (hd : 0 < d)
    (hP : PartitionEvent (openEdges a)) (C : OpenComponent (openEdges a))
    (u : C → ℝ) {j : ℕ} (hres0 : PartitionResolved (openEdges a) ⟨j, 0⟩)
    (h02 : crossingClusterVertices (openEdges a) ⟨j, 0⟩ ⊆ crossingClusterVertices (openEdges a) ⟨j
        + 2, 0⟩)
    (h2C : ∀ x ∈ crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩, x ∈ C.supp)
    (hU3 : ∀ x ∈ triadicCubeFinset d (j + 2) 0, x ∈ C.supp →
      x ∈ crossingClusterVertices (openEdges a) ⟨j + 3, 0⟩)
    (hharm : ∀ (x : Vertex d) (_ : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      envLaplacian a (Rigidity.Section3.extend C u) x = 0)
    {q CM Kρ : ℝ} (hq : 1 < q) (hCM : 0 ≤ CM) (hKρ : 0 ≤ Kρ)
    (hM : avg (cube j (0 : Vertex d)) (fun x => clusterEnergy (openEdges a)
        (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩) (Rigidity.Section3.extend C u) x ^ q) ≤
      CM * avg (enl 1 j (0 : Vertex d)) (clusterEnergy (openEdges a) (crossingClusterVertices
          (openEdges a) ⟨j + 2, 0⟩)
        (Rigidity.Section3.extend C u)) ^ q)
    (hmom : ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
        (((3 : ℝ) ^ (partitionCoarseData hd hP ⟨j, 0⟩ hres0).reachScale z) ^ ((2 : ℝ) * d)) ^
          Real.conjExponent q ≤ Kρ * ((3 : ℝ) ^ j) ^ d) :
    clusterCubeL2 (openEdges a) j (fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x)
        ≤
      partitionCoarseConst d * Real.sqrt (8 * d * 9 ^ d / lam) *
        Real.sqrt (CM ^ (1 / q) * Kρ ^ (1 / Real.conjExponent q)) / 3 ^ j *
          clusterCubeOsc C u (j + 3) := by
  have hl : (0 : ℝ) < lam := lam.2.1
  set f := Rigidity.Section3.extend C u with hfdef
  obtain ⟨E, hEdef⟩ : ∃ E : Vertex d → ℝ,
      E = clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩) f := ⟨_,
          rfl⟩
  rw [← hEdef] at hM
  have hE0 : ∀ z, 0 ≤ E z := fun z => by rw [hEdef]; exact clusterEnergy_nonneg _ _ _ _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ z ∈ enl 1 j (0 : Vertex d), E z := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; exact Finset.sum_nonneg fun z _ => hE0 z
  set N : ℝ := ((3 : ℝ) ^ j) ^ d with hNdef
  have hN : (0 : ℝ) < N := by positivity
  have hF : (0 : ℝ) < 3 ^ d := by positivity
  have hcube : ((cube j (0 : Vertex d)).card : ℝ) = N := card_cube j 0
  have henl : ((enl 1 j (0 : Vertex d)).card : ℝ) = 3 ^ d * N := by
    rw [card_enl, hNdef, ← mul_pow, pow_succ']
  set ρ := (partitionCoarseData hd hP ⟨j, 0⟩ hres0).reachScale with hρdef
  set Cc := partitionCoarseConst d with hCcdef
  -- Lemma 3.2
  have hL : ∑ x ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩, (f x - partitionCoarse C u x) ^ 2 ≤
      Cc ^ 2 * ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
        ((3 : ℝ) ^ ρ z) ^ ((2 : ℝ) * d) *
          gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^
              2 := by
    have h := partition_sum_abs_sub_coarseAnchor_rpow_le hd hP hres0 f (s := 2) (by norm_num)
    have e1 : ∀ x ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
        |f x - f (partitionAnchor (openEdges a) x)| ^ (2 : ℝ) = (f x - partitionCoarse C u x) ^ 2 :=
      fun x _ => by rw [Real.rpow_two, sq_abs]; rfl
    have e2 : ∀ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
        ((3 : ℝ) ^ ρ z) ^ ((2 : ℝ) * d) *
          gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^
              (2 : ℝ) =
        ((3 : ℝ) ^ ρ z) ^ ((2 : ℝ) * d) *
          gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^
              2 :=
      fun z _ => by rw [Real.rpow_two]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Real.rpow_two] at h
    exact h
  -- the energy bound for the gradients on `C_*(□_j)`
  have hgE : ∀ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
      gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^ 2 ≤
          E z := by
    intro z hz
    have hz2 := h02 hz
    rw [gradNormIn, Real.sq_sqrt (mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => by
      split_ifs <;> positivity)), hEdef, clusterEnergy, if_pos hz2, clusterGradSq,
      ← Finset.sum_filter]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hy2, h02 hy1⟩)
      fun _ _ _ => sq_nonneg _
  -- the Hölder step with the Meyers estimate
  have hbq : ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩, (gradNormIn (openGraph (openEdges
      a))
      (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^ 2) ^ q ≤ CM * N * (A / (3 ^ d * N)) ^ q
          := by
    have hq0 : 0 ≤ q := by linarith
    calc ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩, (gradNormIn (openGraph (openEdges a))
          (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^ 2) ^ q
        ≤ ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩, E z ^ q :=
          Finset.sum_le_sum fun z hz => Real.rpow_le_rpow (sq_nonneg _) (hgE z hz) hq0
      _ ≤ ∑ z ∈ cube j (0 : Vertex d), E z ^ q :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun z hz => mem_cube_zero_of_mem_cubeFinset
              (mem_cubeFinset_of_mem_crossingClusterVertices hz))
            fun z _ _ => Real.rpow_nonneg (hE0 z) _
      _ = N * avg (cube j (0 : Vertex d)) (fun x => E x ^ q) := by
          rw [avg, hcube]; field_simp
      _ ≤ N * (CM * avg (enl 1 j (0 : Vertex d)) E ^ q) :=
          mul_le_mul_of_nonneg_left hM hN.le
      _ = CM * N * (A / (3 ^ d * N)) ^ q := by
          rw [avg, henl, ← hAdef]; ring
  have hHold := holder_meyers_bound_of_factor (crossingClusterVertices (openEdges a) ⟨j, 0⟩)
    (a := fun z => ((3 : ℝ) ^ ρ z) ^ ((2 : ℝ) * d))
    (b := fun z => gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j,
        0⟩) f z ^ 2)
    (fun z _ => by positivity) (fun z _ => sq_nonneg _) hq hKρ hCM hN hA0 hF hbq hmom
  set P := CM ^ (1 / q) * Kρ ^ (1 / Real.conjExponent q) with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hsum : ∑ x ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩, (f x - partitionCoarse C u x) ^ 2
      ≤
      Cc ^ 2 * P * (A / 3 ^ d) := by
    have e : ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
        ((3 : ℝ) ^ ρ z) ^ ((2 : ℝ) * d) *
          gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^
              2 =
        ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
          gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩) f z ^
              2 *
            ((3 : ℝ) ^ ρ z) ^ ((2 : ℝ) * d) :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [e] at hL
    calc _ ≤ _ := hL
      _ ≤ Cc ^ 2 * (P * (A / 3 ^ d)) := mul_le_mul_of_nonneg_left hHold (sq_nonneg _)
      _ = Cc ^ 2 * P * (A / 3 ^ d) := by ring
  -- the bound for every constant
  have hCc0 : 0 ≤ Cc := partitionCoarseConst_nonneg d
  set K := Cc * Real.sqrt (8 * d * 9 ^ d / lam) * Real.sqrt P with hKdef
  have hK0 : 0 ≤ K / 3 ^ j := by positivity
  rw [clusterCubeOsc, Real.mul_iInf_of_nonneg hK0]
  refine le_ciInf fun c => ?_
  have hcac := energy_enl_le_caccioppoli_cube_env a C u h2C hU3 hharm c
  rw [← hfdef, ← hEdef, ← hAdef] at hcac
  set Ssum := ∑ x ∈ crossingClusterVertices (openEdges a) ⟨j + 3, 0⟩, (f x - c) ^ 2 with hSsum
  have hSsum0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3j : (0 : ℝ) < 3 ^ j := by positivity
  have hfin : ∑ x ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩, (f x - partitionCoarse C u x) ^ 2
      ≤
      Cc ^ 2 * P * (8 * d / ((lam : ℝ) * ((3 : ℝ) ^ (j + 1)) ^ 2) * Ssum) / 3 ^ d := by
    have h1 := div_le_div_of_nonneg_right hcac hF.le
    calc _ ≤ Cc ^ 2 * P * (A / 3 ^ d) := hsum
      _ ≤ Cc ^ 2 * P * (8 * d / ((lam : ℝ) * ((3 : ℝ) ^ (j + 1)) ^ 2) * Ssum / 3 ^ d) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hR : (K / 3 ^ j) ^ 2 * (Ssum / ((3 : ℝ) ^ (j + 3)) ^ d) =
      Cc ^ 2 * P * (8 * d / ((lam : ℝ) * ((3 : ℝ) ^ (j + 1)) ^ 2) * Ssum) / 3 ^ d / N * 9 := by
    have e27 : ((3 : ℝ) ^ (j + 3)) ^ d = 9 ^ d * 3 ^ d * N := by
      rw [hNdef, ← mul_pow, ← mul_pow, pow_add, mul_comm ((3 : ℝ) ^ j) (3 ^ 3)]; norm_num
    have hNne : N ≠ 0 := hN.ne'
    have e1 : ((3 : ℝ) ^ (j + 1)) ^ 2 = 9 * (3 ^ j) ^ 2 := by rw [pow_succ]; ring
    rw [hKdef, div_pow, mul_pow, mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt (by positivity), e27, e1]
    field_simp
  have key : (∑ x ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩, (f x - partitionCoarse C u x) ^
      2) / N ≤
      (K / 3 ^ j) ^ 2 * (Ssum / ((3 : ℝ) ^ (j + 3)) ^ d) := by
    rw [hR]
    have hX0 : 0 ≤ Cc ^ 2 * P * (8 * d / ((lam : ℝ) * ((3 : ℝ) ^ (j + 1)) ^ 2) * Ssum) / 3 ^ d / N
        := by
      positivity
    calc _ ≤ Cc ^ 2 * P * (8 * d / ((lam : ℝ) * ((3 : ℝ) ^ (j + 1)) ^ 2) * Ssum) / 3 ^ d / N :=
          div_le_div_of_nonneg_right hfin hN.le
      _ ≤ _ := le_mul_of_one_le_right hX0 (by norm_num)
  unfold clusterCubeL2
  rw [← Real.sqrt_sq hK0, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt key

end Rigidity.Conductance
