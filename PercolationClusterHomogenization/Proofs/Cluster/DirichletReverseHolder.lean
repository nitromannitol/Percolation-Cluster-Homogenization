import PercolationClusterHomogenization.Proofs.Cluster.DirichletBoxGeometry
import PercolationClusterHomogenization.Proofs.Cluster.MeyersUniform
import PercolationClusterHomogenization.Proofs.Cluster.ReverseHolder
import PercolationClusterHomogenization.Proofs.Dirichlet.ClusterBoundaryEnergy

/-!
# Boundary reverse Hölder inequality
-/

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- A Sobolev inequality for centered functions implies a bound for functions that vanish on
a prescribed fraction of the cluster. -/
theorem sum_sq_le_of_clusterSobolevTwo_of_zero_fraction {U Z : Finset (Vertex d)}
    (hU : U.Nonempty) (hZU : Z ⊆ U) {κ S : ℝ} (hκ : 0 < κ)
    (hZ : κ * U.card ≤ Z.card) {size : Vertex d → ℝ} (hSob : ClusterSobolevTwo ω U size S)
    (w : Vertex d → ℝ) (hw : ∀ x ∈ Z, w x = 0) :
    ∑ x ∈ U, w x ^ 2 ≤
      (1 + 1 / κ) * S * (∑ x ∈ U, size x ^ (2 * (d : ℝ)) *
        clusterGradSq ω U w x ^ (lowerSobolevTwo d / 2)) ^ (2 / lowerSobolevTwo d) := by
  have hCard : 0 < (U.card : ℝ) := Nat.cast_pos.2 hU.card_pos
  let a : ℝ := (∑ x ∈ U, w x) / U.card
  have ha : (U.card : ℝ) * a = ∑ x ∈ U, w x := by dsimp [a]; field_simp
  have hmean : ∑ x ∈ U, (w x - a) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ha, sub_self]
  have hcenter := hSob (fun x => w x - a) hmean
  simp only [clusterGradSq_sub_const] at hcenter
  set E := ∑ x ∈ U, (w x - a) ^ 2
  have hvar : ∑ x ∈ U, w x ^ 2 = E + (U.card : ℝ) * a ^ 2 := by
    have h := calc
      ∑ x ∈ U, w x ^ 2 = ∑ x ∈ U, ((w x - a) ^ 2 + 2 * a * (w x - a) + a ^ 2) := by
        apply sum_congr rfl
        intro x _
        ring
      _ = E + 2 * a * (∑ x ∈ U, (w x - a)) + (U.card : ℝ) * a ^ 2 := by
        simp only [E, sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    simpa only [hmean, mul_zero, add_zero] using h
  have hzero : (Z.card : ℝ) * a ^ 2 ≤ E := by
    calc (Z.card : ℝ) * a ^ 2 = ∑ x ∈ Z, (w x - a) ^ 2 := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun x hx => by simp [hw x hx]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hZU fun _ _ _ => sq_nonneg _
  have hpart : (U.card : ℝ) * a ^ 2 ≤ E / κ := by
    apply (le_div_iff₀ hκ).2
    rw [show (U.card : ℝ) * a ^ 2 * κ = (κ * U.card) * a ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right hZ (sq_nonneg _)).trans hzero
  rw [hvar]
  calc
    _ ≤ E + E / κ := add_le_add_right hpart E
    _ = (1 + 1 / κ) * E := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcenter (by positivity)

end Rigidity.Proofs.Cluster

namespace Rigidity.Proofs.Cluster

open Finset

/-- A moment bound on the Sobolev weight bounds the weighted Sobolev sum by an
unweighted average on the ambient box. -/
theorem weighted_sobolev_sum_rpow_le_avg {V : Type*} {d : ℕ} {S B : Finset V}
    (hSB : S ⊆ B) (hB : B.Nonempty) (size g : V → ℝ) (hsize : ∀ x, 0 ≤ size x)
    (hg : ∀ x, 0 ≤ g x) {C s t : ℝ} (hC : 0 ≤ C) (hst : s.HolderConjugate t)
    (hd : 0 < d) (hsizeM : ∑ x ∈ S, size x ^ (2 * (d : ℝ) * s) ≤ C * B.card) :
    (∑ x ∈ S, size x ^ (2 * (d : ℝ)) * g x ^ (lowerSobolevTwo d / 2)) ^
      (2 / lowerSobolevTwo d) ≤
        C ^ (2 / (s * lowerSobolevTwo d)) * ((B.card : ℝ) ^ (2 / lowerSobolevTwo d)) *
          avg B (fun x => g x ^ (t * lowerSobolevTwo d / 2)) ^
            (2 / (t * lowerSobolevTwo d)) := by
  let q := lowerSobolevTwo d
  have hq : 0 < q := lowerSobolevTwo_pos hd
  have hs := hst.pos
  have ht := hst.symm.pos
  let N : ℝ := B.card
  have hN : 0 < N := Nat.cast_pos.2 hB.card_pos
  let Y := avg B (fun x => g x ^ (t * q / 2))
  have hYA : (∑ x ∈ B, g x ^ (t * q / 2)) = N * Y := by
    dsimp only [Y, avg, N]
    rw [mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.2 hB.card_pos : (0 : ℝ) < B.card))]
  have hY : 0 ≤ Y := div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hg x) _) hN.le
  have hYsum : ∑ x ∈ S, (g x ^ (q / 2)) ^ t ≤ N * Y := by
    rw [← hYA]
    rw [show (∑ x ∈ S, (g x ^ (q / 2)) ^ t) = ∑ x ∈ S, g x ^ (t * q / 2) by
      refine sum_congr rfl fun x _ => ?_
      rw [← Real.rpow_mul (hg x)]
      congr 1
      ring]
    exact sum_le_sum_of_subset_of_nonneg hSB (fun x _ _ => Real.rpow_nonneg (hg x) _)
  have hA := Real.inner_le_Lp_mul_Lq_of_nonneg S hst
    (f := fun x => size x ^ (2 * (d : ℝ))) (g := fun x => g x ^ (q / 2))
    (fun x _ => Real.rpow_nonneg (hsize x) _) (fun x _ => Real.rpow_nonneg (hg x) _)
  have hM : ∑ x ∈ S, (size x ^ (2 * (d : ℝ))) ^ s ≤ C * N := by
    convert hsizeM using 1
    refine sum_congr rfl fun x _ => ?_
    exact (Real.rpow_mul (hsize x) _ _).symm
  have hA' : ∑ x ∈ S, size x ^ (2 * (d : ℝ)) * g x ^ (q / 2) ≤
      (C * N) ^ (1 / s) * (N * Y) ^ (1 / t) :=
    hA.trans (mul_le_mul
      (Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (Real.rpow_nonneg (hsize x) _) _)
        hM (by positivity))
      (Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (Real.rpow_nonneg (hg x) _) _)
        hYsum (by positivity))
      (Real.rpow_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (Real.rpow_nonneg (hg x) _) _) _)
      (Real.rpow_nonneg (mul_nonneg hC hN.le) _))
  have hFactor : (C * N) ^ (1 / s) * (N * Y) ^ (1 / t) = C ^ (1 / s) * N * Y ^ (1 / t) := by
    rw [Real.mul_rpow hC hN.le, Real.mul_rpow hN.le hY]
    calc
      _ = C ^ (1 / s) * (N ^ (1 / s) * N ^ (1 / t)) * Y ^ (1 / t) := by ring
      _ = _ := by rw [← Real.rpow_add hN, one_div, one_div, hst.inv_add_inv_eq_one, Real.rpow_one]
  have hPow := Real.rpow_le_rpow (sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hsize x) _) (Real.rpow_nonneg (hg x) _))
    hA' (by positivity : 0 ≤ 2 / q)
  rw [hFactor, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC _) hN.le) (Real.rpow_nonneg hY _),
    Real.mul_rpow (Real.rpow_nonneg hC _) hN.le, ← Real.rpow_mul hC, ← Real.rpow_mul hY,
    show 1 / s * (2 / q) = 2 / (s * q) by ring,
    show 1 / t * (2 / q) = 2 / (t * q) by ring] at hPow
  exact hPow

/-- A constant lower bound persists under the mean of a positive real power. -/
theorem le_avg_rpow_inv_of_le {V : Type*} {B : Finset V} (hB : B.Nonempty)
    (g : V → ℝ) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (h : ∀ x ∈ B, a ≤ g x) :
    a ≤ avg B (fun x => g x ^ q) ^ (1 / q) := by
  have hCard : 0 < (B.card : ℝ) := Nat.cast_pos.2 hB.card_pos
  have he : a ^ q ≤ avg B (fun x => g x ^ q) := by
    apply (le_div_iff₀ hCard).2
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => Real.rpow_le_rpow ha (h x hx) hq.le
  have he' := Real.rpow_le_rpow (Real.rpow_nonneg ha _) he (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul ha, mul_one_div_cancel hq.ne', Real.rpow_one] at he'

end Rigidity.Proofs.Cluster

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation

/-- Combine a cutoff estimate with Sobolev's inequality for a zero extension and the
weighted moment bound. Any constant source controlled by the energy is absorbed by its
lower-power average. -/
theorem reverse_holder_of_cutoff_energy {d : ℕ} {ω : Configuration d}
    {B Q S : Finset (Vertex d)} (hB : B.Nonempty) (hQ : Q.Nonempty) (hSB : S ⊆ B)
    (hd : 0 < d) (w G size : Vertex d → ℝ) (hG : ∀ x, 0 ≤ G x)
    (hgrad : ∀ x ∈ S, clusterGradSq ω S w x ≤ G x)
    (hsize : ∀ x, 0 ≤ size x) {a CS CG r K c₁ c₂ s t : ℝ}
    (ha : 0 ≤ a) (haG : ∀ x ∈ B, a ≤ G x)
    (hCS : 0 ≤ CS) (hCG : 0 ≤ CG) (hr : 0 < r)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hst : s.HolderConjugate t)
    (hSob : ∑ x ∈ S, w x ^ 2 ≤ CS *
      (∑ x ∈ S, size x ^ (2 * (d : ℝ)) * clusterGradSq ω S w x ^ (lowerSobolevTwo d / 2)) ^
        (2 / lowerSobolevTwo d))
    (hMoment : ∑ x ∈ S, size x ^ (2 * (d : ℝ) * s) ≤ CG * B.card)
    (hvol : (B.card : ℝ) ^ (2 / lowerSobolevTwo d) ≤ K * Q.card * r ^ 2)
    (hCacc : avg Q G ≤ c₁ / ((Q.card : ℝ) * r ^ 2) * (∑ x ∈ S, w x ^ 2) + c₂ * a) :
    avg Q G ≤
      (c₁ * CS * CG ^ (2 / (s * lowerSobolevTwo d)) * K + c₂) *
        avg B (fun x => G x ^ (t * lowerSobolevTwo d / 2)) ^ (2 / (t * lowerSobolevTwo d)) := by
  let q := lowerSobolevTwo d
  have hq : 0 < q := lowerSobolevTwo_pos hd
  have ht := hst.symm.pos
  let A := avg B (fun x => G x ^ (t * q / 2)) ^ (2 / (t * q))
  have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg (sum_nonneg fun x _ =>
    Real.rpow_nonneg (hG x) _) (Nat.cast_nonneg _)) _
  have haA : a ≤ A := by
    dsimp only [A]
    rw [show 2 / (t * q) = 1 / (t * q / 2) by ring]
    exact le_avg_rpow_inv_of_le hB G ha (by positivity) haG
  let P := CG ^ (2 / (s * q))
  have hP : 0 ≤ P := Real.rpow_nonneg hCG _
  have hGS :
      (∑ x ∈ S, size x ^ (2 * (d : ℝ)) * clusterGradSq ω S w x ^ (q / 2)) ^ (2 / q) ≤
        (∑ x ∈ S, size x ^ (2 * (d : ℝ)) * G x ^ (q / 2)) ^ (2 / q) := by
    apply Real.rpow_le_rpow
    · exact sum_nonneg fun x _ => mul_nonneg
        (Real.rpow_nonneg (hsize x) _) (Real.rpow_nonneg (clusterGradSq_nonneg ω S w x) _)
    · refine sum_le_sum fun x hx => ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (clusterGradSq_nonneg ω S w x) (hgrad x hx) (by positivity))
        (Real.rpow_nonneg (hsize x) _)
    · positivity
  have hSum : ∑ x ∈ S, w x ^ 2 ≤ CS * (P * (B.card : ℝ) ^ (2 / q) * A) :=
    hSob.trans (mul_le_mul_of_nonneg_left
      (hGS.trans (weighted_sobolev_sum_rpow_le_avg hSB hB size G hsize hG hCG hst hd hMoment)) hCS)
  have hvol' : CS * (P * (B.card : ℝ) ^ (2 / q) * A) ≤
      CS * (P * (K * Q.card * r ^ 2) * A) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvol hP) hA) hCS
  have hCard : 0 < (Q.card : ℝ) := Nat.cast_pos.2 hQ.card_pos
  calc
    _ ≤ c₁ / ((Q.card : ℝ) * r ^ 2) * (CS * (P * (K * Q.card * r ^ 2) * A)) + c₂ * A :=
      hCacc.trans (add_le_add (mul_le_mul_of_nonneg_left (hSum.trans hvol') (by positivity))
        (mul_le_mul_of_nonneg_left haA hc₂))
    _ = (c₁ * CS * P * K + c₂) * A := by field_simp
    _ = _ := rfl

end Rigidity.Proofs.Cluster

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

variable {d : ℕ} {ω : Configuration d}

/-- A point in the middle layer of a triple has all its lattice neighbours inside the triple. -/
private theorem isLatticeInterior_of_near_cube {U : TriadicCube d} {k : ℕ} {y x : Vertex d}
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

set_option maxHeartbeats 900000 in
/-- Unit-conductance Dirichlet solutions with Lipschitz data satisfy a local reverse Hölder
inequality for the cluster energy plus the square of the Lipschitz constant. -/
theorem exists_dirichlet_box_reverse_holder (hd : 2 ≤ d) {CG : ℝ} (hCG : 0 ≤ CG) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ k₀ : ℕ, ∀ (ω : Configuration d) (hP : PartitionEvent ω)
      (U : TriadicCube d), PartitionResolved ω U → k₀ ≤ U.scale →
      ∀ (k : ℕ) (y : Vertex d), k ≤ U.scale →
        (∀ z ∈ enl 1 k y, (partitionCube ω z).scale + 1 ≤ k) →
        ∑ z ∈ enl 1 k y, partitionReach ω z ^ (2 * d * (d + 2)) ≤
          ENNReal.ofReal CG * 3 ^ ((k + 1) * d) →
        ∀ (u f : Vertex d → ℝ) (Λ : ℝ), 0 ≤ Λ →
          (fun x : ↥(crossingClusterVertices ω U) => u x.val) ∈ cubeHarmonic ω U →
          (fun x : ↥(crossingClusterVertices ω U) => u x.val - f x.val) ∈
            cubeZeroBoundary ω U →
          (∀ x ∈ crossingClusterVertices ω U, ∀ z ∈ crossingClusterVertices ω U,
            (openGraph ω).Adj x z → |f x - f z| ≤ Λ) →
          let G (x : Vertex d) := 2 * (clusterEnergy ω (crossingClusterVertices ω U) u x + d * Λ ^ 2)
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
    rw [show 2 / (t * lowerSobolevTwo d) = 1 / (t * lowerSobolevTwo d / 2) by ring, hθ,
      one_div_div]
  let K : ℝ := 9 * (3 : ℝ) ^ (d + 2)
  let a₀ : ℝ := 2 * (4 * (3 : ℝ) ^ d + 1)
  let M₀ : ℝ := 32 * d * CS' * CG ^ (2 / (s * lowerSobolevTwo d)) * K + a₀
  let A := max 1 M₀
  refine ⟨A, le_max_left _ _, k₀, ?_⟩
  intro ω hP U hU hk₀U k y hkU hres hreach u f Λ hΛ hu huf hf
  dsimp only
  let D := crossingClusterVertices ω U
  let W := (cube k y).filter (· ∈ D)
  let B := enl 1 k y
  let S := partitionBoxCluster ω (enlSquare k y)
  let T := D.filter fun x => ∀ i : Fin d, |x i - center k y i| ≤ 2 * halfSide k
  let r : ℝ := (3 : ℝ) ^ k / 3
  let a : ℝ := d * Λ ^ 2
  let E := clusterEnergy ω D u
  let G : Vertex d → ℝ := fun x => 2 * (E x + a)
  have hE : ∀ x, 0 ≤ E x := clusterEnergy_nonneg ω D u
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hLarge : ∀ x, a ≤ G x := by intro x; dsimp [G]; linarith only [hE x, ha]
  have hG : ∀ x, 0 ≤ G x := fun x => ha.trans (hLarge x)
  have hBRes := partitionBoxResolved_enlSquare hP hres
  obtain ⟨size, hsize, hSB, -, hSob, hMoment⟩ := hbox hCG ω hP k y hres hreach
  have hT : T ⊆ S := fun x hx => mem_partitionBoxCluster_of_near_cube hd0 hP hU hres
    (mem_filter.1 hx).1 (mem_filter.1 hx).2
  have hTB : T ⊆ B := hT.trans hSB
  have hyB : y ∈ B := cube_subset_enl 1 k y (mem_cube_self k y)
  have hB : B.Nonempty := ⟨y, hyB⟩
  have hQ : (cube k y).Nonempty := ⟨y, mem_cube_self k y⟩
  have hS : S.Nonempty := ⟨partitionAnchor ω y,
    partitionAnchor_mem_partitionBoxCluster hd0 hP hBRes (mem_enlSquare_vertices.2 hyB)⟩
  have hk : 1 ≤ k := (Nat.succ_le_succ (Nat.zero_le _)).trans (hres y hyB)
  have hr₁ : 1 ≤ r := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by
    simpa only [one_mul, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk)
  have hr := zero_lt_one.trans_le hr₁
  obtain ⟨η, hη, hηQ, hηT, hchange, hlip⟩ := exists_dirichlet_box_cutoff (ω := ω) k hk y
  have hQpos := card_cube_pos k y
  have hCacc (F w : Vertex d → ℝ) {L : ℝ} (hL : 0 ≤ L) (hLΛ : L ≤ Λ)
      (htrace : ∀ (x : ↥D), ¬ U.IsLatticeInterior x.val → η x.val = 0 ∨ u x.val = F x.val)
      (hF : ∀ x ∈ D, ∀ z ∈ D, (openGraph ω).Adj x z → |F x - F z| ≤ L)
      (hw : ∀ x ∈ T, u x - F x = w x) :
      avg (cube k y) G ≤ 32 * d / ((cube k y).card * r ^ 2) * (∑ x ∈ S, w x ^ 2) + a₀ * a := by
    have hbound := sum_clusterGradSq_le_of_dirichlet_cutoff (S := T) (W := W) u F η hr₁
      (fun x hx => (mem_filter.1 hx).2) hu htrace hη (fun x hx => hηQ x (mem_filter.1 hx).1)
      (fun x hx hn => mem_filter.2 ⟨hx, hηT x hn⟩)
      (fun x hx z hadj hn => mem_filter.2 ⟨hx, hchange x z hadj hn⟩) hlip hF
    have hsum : ∑ x ∈ T, (u x - F x) ^ 2 ≤ ∑ x ∈ S, w x ^ 2 := by
      rw [show (∑ x ∈ T, (u x - F x) ^ 2) = ∑ x ∈ T, w x ^ 2 from
        sum_congr rfl fun x hx => by rw [hw x hx]]
      exact sum_le_sum_of_subset_of_nonneg hT (fun x _ _ => sq_nonneg (w x))
    have hCard : (T.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hTB
    have hLsq := pow_le_pow_left₀ hL hLΛ 2
    have hdata : 4 * d * T.card * L ^ 2 ≤ 4 * (3 : ℝ) ^ d * (cube k y).card * a := by
      calc
        _ ≤ 4 * d * (B.card : ℝ) * Λ ^ 2 := by
          exact mul_le_mul (by gcongr) hLsq (sq_nonneg _) (by positivity)
        _ = _ := by rw [show B = enl 1 k y from rfl, card_enl_eq, pow_one]; dsimp [a]; ring
    have hEeq : ∑ x ∈ cube k y, E x = ∑ x ∈ W, clusterGradSq ω D u x := by
      simp only [E, clusterEnergy, W, sum_filter]
    have hAvg : avg (cube k y) G =
        2 * ((∑ x ∈ W, clusterGradSq ω D u x) / (cube k y).card + a) := by
      dsimp only [avg, G]
      rw [← mul_sum, sum_add_distrib, hEeq, sum_const, nsmul_eq_mul]
      field_simp [hQpos.ne']
    rw [hAvg]
    have hmain := hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsum (by positivity)) hdata)
    calc
      _ ≤ 2 * ((16 * d / r ^ 2 * (∑ x ∈ S, w x ^ 2) +
          4 * (3 : ℝ) ^ d * (cube k y).card * a) / (cube k y).card + a) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hmain hQpos.le) a)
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
      (∀ x ∈ S, clusterGradSq ω S w x ≤ G x) ∧
      (∑ x ∈ S, w x ^ 2 ≤ CS' *
        (∑ x ∈ S, size x ^ (2 * (d : ℝ)) * clusterGradSq ω S w x ^ (lowerSobolevTwo d / 2)) ^
          (2 / lowerSobolevTwo d)) ∧
      avg (cube k y) G ≤ 32 * d / ((cube k y).card * r ^ 2) * (∑ x ∈ S, w x ^ 2) + a₀ * a := by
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
        have hGrad := clusterGradSq_le_of_subset ω hSU u x
        rw [show clusterGradSq ω S w x = clusterGradSq ω S u x from
          clusterGradSq_sub_const ω S u m x]
        have hE' : E x = clusterGradSq ω D u x := if_pos (hSU hx)
        exact (hGrad.trans_eq hE'.symm).trans (by dsimp [G]; linarith only [ha, hE x])
      · refine (hSob w hMean).trans (mul_le_mul_of_nonneg_right hCSle ?_)
        exact Real.rpow_nonneg (sum_nonneg fun x _ =>
          mul_nonneg (Real.rpow_nonneg (hsize x) _)
            (Real.rpow_nonneg (clusterGradSq_nonneg ω S w x) _)) _
      · refine hCacc (fun _ => m) w (L := 0) le_rfl hΛ (fun x hx => Or.inl ?_)
          (fun _ _ _ _ _ => by simp) (fun _ _ => rfl)
        by_contra hηx
        exact hx (isLatticeInterior_of_near_cube hBU (hηT x.val hηx))
    · have hout : ∃ z ∈ B, z ∉ U.vertices := by
        simpa only [Set.not_subset, Finset.mem_coe] using hBU
      have hFrac := exterior_fraction_partitionBoxCluster hd0 hP hkU hk₀U hBRes hout
        (sum_partition_side_le_of_reach_moment hd0 hP hCG hreach) hk₀'
      let w := zeroTraceDifference (ω := ω) U u f
      refine ⟨w, fun x _ => clusterGradSq_zeroTraceDifference_le u f huf hf S x, ?_, ?_⟩
      · refine sum_sq_le_of_clusterSobolevTwo_of_zero_fraction hS (sdiff_subset : S \ U.toIntegerCube.vertices ⊆ S)
          hκ hFrac hSob w ?_
        intro x hx
        have hxD : x ∉ D := fun h => (mem_sdiff.1 hx).2
          ((U.mem_toIntegerCube_vertices x).2 (U.crossingCluster_subset ω (mem_crossingClusterVertices.1 h)))
        exact if_neg hxD
      · refine hCacc f w hΛ le_rfl (fun x hx => Or.inr (sub_eq_zero.mp (huf x hx))) hf ?_
        intro x hx
        exact (if_pos ((mem_filter.1 hx).1)).symm
  have h := reverse_holder_of_cutoff_energy hB hQ hSB hd0 w G size hG hGrad hsize
    ha (fun x _ => hLarge x) hCS' hCG hr (by positivity)
    (by dsimp [a₀]; positivity) hst hSq hMoment' hvol hBound
  rw [hθ, hθ'] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M₀)
    (Real.rpow_nonneg (div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hG x) _)
      (Nat.cast_nonneg _)) _))

end Rigidity.Proofs.Cluster
