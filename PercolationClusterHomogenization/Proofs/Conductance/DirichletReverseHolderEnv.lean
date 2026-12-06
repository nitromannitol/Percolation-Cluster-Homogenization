import PercolationClusterHomogenization.Proofs.Conductance.DirichletCutoffEnv
import PercolationClusterHomogenization.Proofs.Cluster.DirichletReverseHolder

/-!
# Boundary reverse Hölder inequality with conductances

The weighted version of `exists_dirichlet_box_reverse_holder` of `DirichletReverseHolder`: a
solution of the Dirichlet problem for the weighted form with Lipschitz datum satisfies a local
reverse Hölder inequality for the (unit) cluster energy plus the square of the Lipschitz constant.
The proof is the unit proof, with `sum_clusterGradSq_le_of_dirichlet_cutoff_env` in place of the
cutoff estimate; the constants acquire the factor `ℓ = λ⁻¹`: the constant `a₀` becomes
`2 (4 · 3^d ℓ + 1)` and the constant `A` of the reverse Hölder inequality is
`max 1 (32 d ℓ C_S' C_G^{2 / (s q)} K + a₀)`. It depends on `λ`, `d` and `C_G`, and it is chosen
before the environment.
-/

namespace Rigidity.Conductance

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- A point in the middle layer of a triple has all its lattice neighbours inside the triple. -/
theorem isLatticeInterior_of_near_cube {U : TriadicCube d} {k : ℕ} {y x : Vertex d}
    (hBU : (↑(enl 1 k y) : Set (Vertex d)) ⊆ U.vertices)
    (hx : ∀ i : Fin d, |x i - center k y i| ≤ 2 * halfSide k) :
    U.IsLatticeInterior x := by
  intro z hz
  apply hBU
  change z ∈ enl 1 k y
  rw [enl, mem_box]
  intro i
  have hL := lattice_adj_iff_l1Dist.mp hz
  have hzx : |z i - x i| ≤ 1 := by
    rw [abs_sub_comm, ← hL]
    exact single_le_sum (fun i _ => abs_nonneg (x i - z i)) (mem_univ i)
  have hhalf : halfSide (k + 1) = 3 * halfSide k + 1 := rfl
  exact (abs_sub_le _ _ _).trans (by linarith only [hzx, hx i, hhalf, halfSide_nonneg k])

/-- Weighted Dirichlet solutions with Lipschitz datum satisfy a local reverse Hölder inequality for
the cluster energy plus the square of the Lipschitz constant. -/
theorem exists_envDirichlet_box_reverse_holder (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) {CG : ℝ}
    (hCG : 0 ≤ CG) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ k₀ : ℕ, ∀ (a : Environment d lam) (hP : PartitionEvent (openEdges a))
      (U : TriadicCube d), PartitionResolved (openEdges a) U → k₀ ≤ U.scale →
      ∀ (k : ℕ) (y : Vertex d), k ≤ U.scale →
        (∀ z ∈ enl 1 k y, (partitionCube (openEdges a) z).scale + 1 ≤ k) →
        ∑ z ∈ enl 1 k y, partitionReach (openEdges a) z ^ (2 * d * (d + 2)) ≤
          ENNReal.ofReal CG * 3 ^ ((k + 1) * d) →
        ∀ (u f : Vertex d → ℝ) (Λ : ℝ), 0 ≤ Λ →
          (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x.val) ∈ envCubeHarmonic a U →
          (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x.val - f x.val) ∈
            cubeZeroBoundary (openEdges a) U →
          (∀ x ∈ crossingClusterVertices (openEdges a) U,
            ∀ z ∈ crossingClusterVertices (openEdges a) U,
            (openGraph (openEdges a)).Adj x z → |f x - f z| ≤ Λ) →
          let G (x : Vertex d) := 2 * (clusterEnergy (openEdges a)
            (crossingClusterVertices (openEdges a) U) u x + d * Λ ^ 2)
          avg (cube k y) G ≤ A *
            avg (enl 1 k y) (fun x => G x ^ ((d : ℝ) / (d + 1))) ^ (((d : ℝ) + 1) / d) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd0
  obtain ⟨CS, hCS, hbox⟩ := GeneralDim.exists_box_rh_cube hd
  let c : ℝ := (3 : ℝ)⁻¹ ^ d
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (2 * CG / c) (by norm_num : (1 : ℝ) < 3)
  have hk₀' : 2 * CG ≤ c * 3 ^ k₀ :=
    ((div_lt_iff₀ hc).1 hk₀).le.trans_eq (mul_comm _ _)
  let κ := c / (2 * (3 : ℝ) ^ (d * k₀))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let CS' := (1 + 1 / κ) * CS
  have hCS' : 0 ≤ CS' := by dsimp [CS']; positivity
  have hCSle : CS ≤ CS' := le_mul_of_one_le_left hCS (le_add_of_nonneg_right (by positivity))
  let s : ℝ := d + 2
  let t : ℝ := (d + 2) / (d + 1 : ℝ)
  have hst : s.HolderConjugate t := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp [s]; linarith, ?_⟩
    dsimp [s, t]
    field_simp
    ring
  have hθ : t * lowerSobolevTwo d / 2 = (d : ℝ) / (d + 1) := by
    dsimp [t, lowerSobolevTwo]
    field_simp
  have hθ' : 2 / (t * lowerSobolevTwo d) = ((d : ℝ) + 1) / d := by
    rw [show 2 / (t * lowerSobolevTwo d) = 1 / (t * lowerSobolevTwo d / 2) by ring_nf, hθ,
      one_div_div]
  let K : ℝ := 9 * (3 : ℝ) ^ (d + 2)
  let ℓ : ℝ := (lam : ℝ)⁻¹
  have hℓ : 0 ≤ ℓ := inv_nonneg.2 lam.2.1.le
  let a₀ : ℝ := 2 * (4 * (3 : ℝ) ^ d * ℓ + 1)
  let M₀ : ℝ := 32 * d * ℓ * CS' * CG ^ (2 / (s * lowerSobolevTwo d)) * K + a₀
  let A := max 1 M₀
  refine ⟨A, le_max_left _ _, k₀, ?_⟩
  intro a hP U hU hk₀U k y hkU hres hreach u f Λ hΛ hu huf hf
  have huf' : (fun x : ↥(crossingClusterVertices (openEdges a) U) => u x.val - f x.val) ∈
      cubeZeroBoundary (openEdges a) U := huf
  dsimp only
  let D := crossingClusterVertices (openEdges a) U
  let W := (cube k y).filter (· ∈ D)
  let B := enl 1 k y
  let S := partitionBoxCluster (openEdges a) (enlSquare k y)
  let T := D.filter fun x => ∀ i : Fin d, |x i - center k y i| ≤ 2 * halfSide k
  let r : ℝ := (3 : ℝ) ^ k / 3
  let ra : ℝ := d * Λ ^ 2
  let E := clusterEnergy (openEdges a) D u
  let G : Vertex d → ℝ := fun x => 2 * (E x + ra)
  have hE : ∀ x, 0 ≤ E x := clusterEnergy_nonneg (openEdges a) D u
  have ha : 0 ≤ ra := by dsimp [ra]; positivity
  have hLarge : ∀ x, ra ≤ G x := by intro x; dsimp [G]; linarith only [hE x, ha]
  have hG : ∀ x, 0 ≤ G x := fun x => ha.trans (hLarge x)
  have hBRes := partitionBoxResolved_enlSquare hP hres
  obtain ⟨size, hsize, hSB, -, hSob, hMoment⟩ := hbox hCG (openEdges a) hP k y hres hreach
  have hT : T ⊆ S := fun x hx => mem_partitionBoxCluster_of_near_cube hd0 hP hU hres
    (mem_filter.1 hx).1 (mem_filter.1 hx).2
  have hTB : T ⊆ B := hT.trans hSB
  have hyB : y ∈ B := cube_subset_enl 1 k y (mem_cube_self k y)
  have hB : B.Nonempty := ⟨y, hyB⟩
  have hQ : (cube k y).Nonempty := ⟨y, mem_cube_self k y⟩
  have hS : S.Nonempty := ⟨partitionAnchor (openEdges a) y,
    partitionAnchor_mem_partitionBoxCluster hd0 hP hBRes (mem_enlSquare_vertices.2 hyB)⟩
  have hk : 1 ≤ k := (Nat.succ_le_succ (Nat.zero_le _)).trans (hres y hyB)
  have hr₁ : 1 ≤ r := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by
    simpa only [one_mul, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk)
  have hr := zero_lt_one.trans_le hr₁
  obtain ⟨η, hη, hηQ, hηT, hchange, hlip⟩ := exists_dirichlet_box_cutoff (ω := openEdges a) k hk y
  have hQpos := card_cube_pos k y
  have hCacc (F w : Vertex d → ℝ) {L : ℝ} (hL : 0 ≤ L) (hLΛ : L ≤ Λ)
      (htrace : ∀ (x : ↥D), ¬ U.IsLatticeInterior x.val → η x.val = 0 ∨ u x.val = F x.val)
      (hF : ∀ x ∈ D, ∀ z ∈ D, (openGraph (openEdges a)).Adj x z → |F x - F z| ≤ L)
      (hw : ∀ x ∈ T, u x - F x = w x) :
      avg (cube k y) G ≤ 32 * d * ℓ / ((cube k y).card * r ^ 2) * (∑ x ∈ S, w x ^ 2) + a₀ * ra := by
    have hbound := sum_clusterGradSq_le_of_dirichlet_cutoff_env (a := a) (S := T) (W := W) u F η hr₁
      (fun x hx => (mem_filter.1 hx).2) hu htrace hη (fun x hx => hηQ x (mem_filter.1 hx).1)
      (fun x hx hn => mem_filter.2 ⟨hx, hηT x hn⟩)
      (fun x hx z hadj hn => mem_filter.2 ⟨hx, hchange x z hadj hn⟩) hlip hF
    have hsum : ∑ x ∈ T, (u x - F x) ^ 2 ≤ ∑ x ∈ S, w x ^ 2 := by
      rw [show (∑ x ∈ T, (u x - F x) ^ 2) = ∑ x ∈ T, w x ^ 2 from
        sum_congr rfl fun x hx => by rw [hw x hx]]
      exact sum_le_sum_of_subset_of_nonneg hT (fun x _ _ => sq_nonneg (w x))
    have hCard : (T.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hTB
    have hLsq := pow_le_pow_left₀ hL hLΛ 2
    have hdata : 4 * d * T.card * L ^ 2 ≤ 4 * (3 : ℝ) ^ d * (cube k y).card * ra := by
      calc
        _ ≤ 4 * d * (B.card : ℝ) * Λ ^ 2 := by
          exact mul_le_mul (by gcongr) hLsq (sq_nonneg _) (by positivity)
        _ = _ := by rw [show B = enl 1 k y from rfl, card_enl_eq, pow_one]; dsimp [ra]; ring
    have hEeq : ∑ x ∈ cube k y, E x = ∑ x ∈ W, clusterGradSq (openEdges a) D u x := by
      simp only [E, clusterEnergy, W, sum_filter]
    have hAvg : avg (cube k y) G =
        2 * ((∑ x ∈ W, clusterGradSq (openEdges a) D u x) / (cube k y).card + ra) := by
      dsimp only [avg, G]
      rw [← mul_sum, sum_add_distrib, hEeq, sum_const, nsmul_eq_mul]
      field_simp [hQpos.ne']
    rw [hAvg]
    have hmain := hbound.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hsum (by positivity)) hdata) hℓ)
    calc
      _ ≤ 2 * (ℓ * (16 * d / r ^ 2 * (∑ x ∈ S, w x ^ 2) +
          4 * (3 : ℝ) ^ d * (cube k y).card * ra) / (cube k y).card + ra) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hmain hQpos.le) ra)
          (by norm_num)
      _ = _ := by dsimp [a₀]; field_simp [hQpos.ne', hr.ne']; ring
  have hvol : (B.card : ℝ) ^ (2 / lowerSobolevTwo d) ≤ K * (cube k y).card * r ^ 2 := by
    rw [show B = enl 1 k y from rfl, card_enl, ← pow_mul, triadic_volume_relation hd0 k,
      card_cube, ← pow_mul]
    dsimp only [K, r]
    exact le_of_eq (by ring)
  have hMoment' : ∑ x ∈ S, size x ^ (2 * (d : ℝ) * s) ≤ CG * B.card := by
    rw [show B = enl 1 k y from rfl, card_enl, ← pow_mul]
    exact hMoment
  obtain ⟨w, hGrad, hSq, hBound⟩ : ∃ w : Vertex d → ℝ,
      (∀ x ∈ S, clusterGradSq (openEdges a) S w x ≤ G x) ∧
      (∑ x ∈ S, w x ^ 2 ≤ CS' *
        (∑ x ∈ S, size x ^ (2 * (d : ℝ)) *
          clusterGradSq (openEdges a) S w x ^ (lowerSobolevTwo d / 2)) ^
          (2 / lowerSobolevTwo d)) ∧
      avg (cube k y) G ≤ 32 * d * ℓ / ((cube k y).card * r ^ 2) * (∑ x ∈ S, w x ^ 2) + a₀ * ra := by
    by_cases hBU : (↑B : Set (Vertex d)) ⊆ U.vertices
    · let m := (∑ x ∈ S, u x) / S.card
      let w : Vertex d → ℝ := fun x => u x - m
      have hScard : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
      have hMean : ∑ x ∈ S, w x = 0 := by
        dsimp only [w, m]
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hScard.ne', sub_self]
      have hSU : S ⊆ D := partitionBoxCluster_subset_crossingClusterVertices hd0 hP hBRes hU
        (fun z hz => hBU (mem_enlSquare_vertices.1 (Finset.mem_coe.1 hz)))
      refine ⟨w, ?_, ?_, ?_⟩
      · intro x hx
        have hGrad := clusterGradSq_le_of_subset (openEdges a) hSU u x
        rw [show clusterGradSq (openEdges a) S w x = clusterGradSq (openEdges a) S u x from
          clusterGradSq_sub_const (openEdges a) S u m x]
        have hE' : E x = clusterGradSq (openEdges a) D u x := if_pos (hSU hx)
        exact (hGrad.trans_eq hE'.symm).trans (by dsimp [G]; linarith only [ha, hE x])
      · refine (hSob w hMean).trans (mul_le_mul_of_nonneg_right hCSle ?_)
        exact Real.rpow_nonneg (sum_nonneg fun x _ =>
          mul_nonneg (Real.rpow_nonneg (hsize x) _)
            (Real.rpow_nonneg (clusterGradSq_nonneg (openEdges a) S w x) _)) _
      · refine hCacc (fun _ => m) w (L := 0) le_rfl hΛ (fun x hx => Or.inl ?_)
          (fun _ _ _ _ _ => by simp) (fun _ _ => rfl)
        by_contra hηx
        exact hx (isLatticeInterior_of_near_cube hBU (hηT x.val hηx))
    · have hout : ∃ z ∈ B, z ∉ U.vertices := by
        simpa only [Set.not_subset, Finset.mem_coe] using hBU
      have hFrac := exterior_fraction_partitionBoxCluster hd0 hP hkU hk₀U hBRes hout
        (sum_partition_side_le_of_reach_moment hd0 hP hCG hreach) hk₀'
      let w := zeroTraceDifference (ω := openEdges a) U u f
      refine ⟨w, fun x _ => clusterGradSq_zeroTraceDifference_le u f huf' hf S x, ?_, ?_⟩
      · refine sum_sq_le_of_clusterSobolevTwo_of_zero_fraction hS
          (sdiff_subset : S \ U.toIntegerCube.vertices ⊆ S)
          hκ hFrac hSob w ?_
        intro x hx
        have hxD : x ∉ D := fun h => (mem_sdiff.1 hx).2
          ((U.mem_toIntegerCube_vertices x).2
            (U.crossingCluster_subset (openEdges a) (mem_crossingClusterVertices.1 h)))
        exact if_neg hxD
      · refine hCacc f w hΛ le_rfl (fun x hx => Or.inr (sub_eq_zero.mp (huf x hx))) hf ?_
        intro x hx
        exact (if_pos ((mem_filter.1 hx).1)).symm
  have h := reverse_holder_of_cutoff_energy hB hQ hSB hd0 w G size hG hGrad hsize
    ha (fun x _ => hLarge x) hCS' hCG hr (mul_nonneg (by positivity) hℓ)
    (by dsimp [a₀]; positivity) hst hSq hMoment' hvol hBound
  rw [hθ, hθ'] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M₀)
    (Real.rpow_nonneg (div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hG x) _)
      (Nat.cast_nonneg _)) _))

end Rigidity.Conductance
