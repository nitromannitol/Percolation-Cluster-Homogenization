import PercolationClusterHomogenization.Proofs.Cluster.SobolevPartition
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHProb

/-!
# A fixed higher moment of the function from its quadratic edge energy
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- The exponent for an above-quadratic moment of the function on the cluster. -/
noncomputable def fixedSobolevExponent (d : ℕ) : ℝ :=
  2 + 1 / (d : ℝ)

/-- A fixed moment of the reach in the mean-zero Sobolev estimate controls an
above-quadratic moment of the function using only its quadratic edge energy. -/
theorem exists_partition_sum_rpow_le_of_sum_eq_zero_fixed_reach (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (U : TriadicCube d)
      (hU : PartitionResolved ω U) (f : Vertex d → ℝ) {R : ℝ}, 0 ≤ R →
      (∑ z ∈ crossingClusterVertices ω U,
        ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hU).reachScale z) ^ rhReachExp d) ≤ R →
      ∑ z ∈ crossingClusterVertices ω U, f z = 0 →
      let s := fixedSobolevExponent d
      (∑ z ∈ crossingClusterVertices ω U, |f z| ^ s) ≤
        K * R ^ (1 + s / (d : ℝ) - s / 2) *
          (∑ z ∈ crossingClusterVertices ω U,
            gradNormIn (openGraph ω) (crossingClusterVertices ω U) f z ^ 2) ^ (s / 2) := by
  have hd0 : 0 < d := by omega
  let D : ℝ := d
  let s := fixedSobolevExponent d
  let t := s * D / (s + D)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast hd0
  have hD2 : 2 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hs2 : 2 ≤ s := by
    dsimp [s, fixedSobolevExponent]
    exact le_add_of_nonneg_right (by positivity)
  have hs : 0 < s := by linarith
  have hSD : 0 < s + D := by positivity
  have hSD' : s * D = 2 * D + 1 := by
    dsimp [s, fixedSobolevExponent]
    rw [add_mul, one_div_mul_cancel hD.ne']
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t < 2 := by
    apply (div_lt_iff₀ hSD).2
    linarith only [hSD', hs2]
  let a := 2 / (2 - t)
  let b := 2 / t
  have hgap : 0 < 2 - t := sub_pos.2 ht2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a.HolderConjugate b := by
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · dsimp [a]
      exact (lt_div_iff₀ hgap).2 (by linarith only [ht])
    · dsimp [a, b]
      field_simp
      ring
  have hta : t * D * a ≤ (rhReachExp d : ℝ) := by
    dsimp only [a]
    rw [← mul_div_assoc, div_le_iff₀ hgap]
    have hn : t * (D + 3) ≤ 2 * (D + 2) := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hSD, hSD']
      nlinarith only [hD, mul_nonneg (show 0 ≤ 2 * (D + 2) by positivity) (sub_nonneg.2 hs2)]
    have hm : t ≤ (D + 2) * (2 - t) := by nlinarith only [hn]
    have hk := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * D by positivity)
    simp only [rhReachExp, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    change t * D * 2 ≤ 2 * D * (D + 2) * (2 - t)
    linarith only [hk]
  have htb : t * b = 2 := by dsimp [b]; field_simp
  have hst : s / t = 1 + s / D := by
    dsimp only [t]
    field_simp [hD.ne', hs.ne']
    ring
  have hα : (1 / a) * (s / t) = 1 + s / D - s / 2 := by
    have hinv : 1 / a = 1 - t / 2 := by
      dsimp [a]
      field_simp
    rw [hinv]
    calc _ = s / t - s / 2 := by field_simp
      _ = _ := by rw [hst]
  have hβ : (1 / b) * (s / t) = s / 2 := by
    dsimp [b]
    field_simp
  have hsd : D / (D - 1) ≤ s := by
    refine ((div_le_iff₀ (show 0 < D - 1 by linarith)).2 ?_).trans hs2
    linarith only [hD2]
  obtain ⟨K, hK, hSob⟩ := exists_partition_sum_rpow_le_of_sum_eq_zero
    hd (s := s) (t := t) hsd rfl
  refine ⟨K, hK, fun ω hP U hU f R hR hm hf => ?_⟩
  dsimp only
  let C := crossingClusterVertices ω U
  let w : Vertex d → ℝ := fun z => (3 : ℝ) ^ (partitionCoarseData hd0 hP U hU).reachScale z
  let g := gradNormIn (openGraph ω) C f
  have hw (z : Vertex d) : 1 ≤ w z := one_le_pow₀ (by norm_num)
  have hg (z : Vertex d) : 0 ≤ g z := gradNormIn_nonneg _ _ _ _
  let G : ℝ := ∑ z ∈ C, g z ^ 2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : (∑ z ∈ C, (w z ^ (t * D)) ^ a) ≤ R := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans hm
    rw [← Real.rpow_mul (by linarith only [hw z]), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hw z) hta
  have heG : (∑ z ∈ C, (g z ^ t) ^ b) = G := by
    apply Finset.sum_congr rfl
    intro z _
    rw [← Real.rpow_mul (hg z), htb, Real.rpow_two]
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg C hab
    (f := fun z => w z ^ (t * D)) (g := fun z => g z ^ t)
    (fun z _ => Real.rpow_nonneg (by linarith only [hw z]) _)
    (fun z _ => Real.rpow_nonneg (hg z) _)
  rw [heG] at hH
  have hsum : (∑ z ∈ C, w z ^ (t * D) * g z ^ t) ≤ R ^ (1 / a) * G ^ (1 / b) := by
    refine hH.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hG _))
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ _) _) _)
      hW (by positivity)
  have hnonneg : 0 ≤ ∑ z ∈ C, w z ^ (t * D) * g z ^ t :=
    Finset.sum_nonneg fun z _ => mul_nonneg
      (Real.rpow_nonneg (by linarith only [hw z]) _) (Real.rpow_nonneg (hg z) _)
  have hpow := Real.rpow_le_rpow hnonneg hsum (show 0 ≤ s / t by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hR _) (Real.rpow_nonneg hG _),
    ← Real.rpow_mul hR, ← Real.rpow_mul hG, hα, hβ] at hpow
  exact (hSob ω hP U hU f hf).trans ((mul_le_mul_of_nonneg_left hpow hK).trans_eq (by ring))

/-- Interpolate the midpoint of two finite-sum moments by Cauchy–Schwarz. -/
theorem sum_abs_rpow_midpoint_le {V : Type*} (S : Finset V) (f : V → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ z ∈ S, |f z| ^ ((2 + s) / 2) ≤
      (∑ z ∈ S, f z ^ 2) ^ (1 / 2 : ℝ) * (∑ z ∈ S, |f z| ^ s) ^ (1 / 2 : ℝ) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S Real.HolderConjugate.two_two
    (f := fun z => |f z|) (g := fun z => |f z| ^ (s / 2))
    (fun z _ => abs_nonneg _) (fun z _ => Real.rpow_nonneg (abs_nonneg _) _)
  have eL (z : V) : |f z| * |f z| ^ (s / 2) = |f z| ^ ((2 + s) / 2) := by
    calc _ = |f z| ^ (1 : ℝ) * |f z| ^ (s / 2) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add' (abs_nonneg _)]
        · congr 1; ring
        · linarith only [hs]
  have eR (z : V) : (|f z| ^ (s / 2)) ^ (2 : ℝ) = |f z| ^ s := by
    rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ (by norm_num)]
  simpa only [eL, eR, Real.rpow_two, sq_abs] using h

end Rigidity.Proofs.Regularity
