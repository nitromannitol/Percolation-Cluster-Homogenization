import PercolationClusterHomogenization.Proofs.Regularity.SmoothingMismatchHighMoment
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingMismatchLowMoment
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingMismatchInterpolation

/-!
# Squared discrepancy of the smoothed cluster data
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet
open scoped Classical

variable {d : ℕ}

/-- Moving averages preserve the subtraction of a constant. -/
theorem cubeAverage_sub_const {N : ℕ} (hN : 0 < N) (f : Vertex d → ℝ) (a : ℝ) (x : Vertex d) :
    cubeAverage N (fun y => f y - a) x = cubeAverage N f x - a := by
  have hcard : ((cornerCube x N).vertices.card : ℝ) = (N : ℝ) ^ d := by
    rw [card_vertices]
    simp only [cornerCube, Nat.cast_pow]
  unfold cubeAverage
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, sub_div,
    mul_div_cancel_left₀ _ (by positivity)]

/-- A fixed higher moment and quadratic energy on the parent control the squared
smoothing discrepancy by a positive power of the ratio of the two sides. -/
theorem exists_smoothed_cluster_mismatch_sq_le (hd : 2 ≤ d) {R G H P : ℝ}
    (hR : 0 ≤ R) (hG : 0 ≤ G) (hH : 0 ≤ H) (hP : 0 ≤ P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hp : PartitionEvent ω)
      (U : TriadicCube d) (hU : PartitionResolved ω U)
      (A B : Finset (Vertex d)) (hA : A ⊆ crossingClusterVertices ω U)
      (hBU : B ⊆ U.toIntegerCube.vertices)
      (N : ℕ) (hN : 0 < N) (hB : ∀ x ∈ A, (cornerCube x N).vertices ⊆ B)
      (u : Vertex d → ℝ) (a : ℝ) (M : ℝ) (hM : 0 ≤ M),
      let C := crossingClusterVertices ω U
      let V := U.latticeVolume
      let L := (3 : ℝ) ^ U.scale
      let b := fixedMismatchExponent d
      (∑ z ∈ C, ((3 : ℝ) ^ (partitionCoarseData (by omega) hp U hU).reachScale z) ^ (2 * d)) ≤ R * V →
      (∑ z ∈ C, gradNormIn (openGraph ω) C u z ^ 2) ≤ V * M ^ 2 →
      (∑ z ∈ B, ∑ j : Fin d, |u (partitionAnchor ω (z + unit j)) - u (partitionAnchor ω z)|) ≤
        G * V * M →
      (∑ z ∈ C, |u z - a| ^ fixedSobolevExponent d) ≤ V * (H * L * M) ^ fixedSobolevExponent d →
      (∑ z ∈ B, ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (4 * d ^ 2 + d)) ≤ V * P →
      (∑ x ∈ A, (u x - cubeAverage N (fun y => u (partitionAnchor ω y)) x) ^ 2) / V ≤
        K * (L * M) ^ 2 * ((N : ℝ) / L) ^ ((b - 2) / (b - 1)) := by
  let c₀ := 3 / 2 * (2 * ((3 : ℕ) : ℝ) + 2) ^ d * (2 * ((3 : ℕ) : ℝ) + 1) ^ d *
    (2 * √(d : ℝ))
  let b := fixedMismatchExponent d
  let θ := (b - 2) / (b - 1)
  let J₀ := c₀ * √R + G
  let K₀ := (2 : ℝ) ^ (b - 1) * (1 + P ^ (1 / fixedMismatchHolderExponent d)) * H ^ b
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : 2 < b := by dsimp [b, fixedMismatchExponent]; linarith [show 0 < (1 : ℝ) / (2 * d) by positivity]
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨J₀ ^ θ * K₀ ^ (1 - θ), by positivity, ?_⟩
  intro ω hp U hU A B hA hBU N hN hB u a M hM
  dsimp only
  intro hreach hgrad hvariation hhigh hpart
  let C := crossingClusterVertices ω U
  let V := U.latticeVolume
  let L := (3 : ℝ) ^ U.scale
  let w (y : Vertex d) := u (partitionAnchor ω y)
  let D (x : Vertex d) := u x - cubeAverage N w x
  let J := J₀ * ((N : ℝ) / L)
  have hV : 0 < V := U.latticeVolume_pos
  have hL : 0 < L := by dsimp [L]; positivity
  have hO (x : Vertex d) (hx : x ∈ A) (o : Vertex d) (ho : o ∈ (cornerCube 0 N).vertices) :
      x + o ∈ B := by
    apply hB x hx
    rw [IntegerCube.mem_vertices] at ho ⊢
    simp only [cornerCube, Pi.zero_apply, zero_add, Pi.add_apply] at ho ⊢
    intro j
    obtain ⟨h₁, h₂⟩ := ho j
    constructor <;> linarith
  have hlow := sum_abs_sub_cubeAverage_anchor_le (by omega) hp hU u A B hA hN hO hvariation
  have hr' := Real.sqrt_le_sqrt hreach
  have hg' := Real.sqrt_le_sqrt hgrad
  change √(∑ z ∈ C, ((3 : ℝ) ^ (partitionCoarseData (by omega) hp U hU).reachScale z) ^ (2 * d)) ≤
    √(R * V) at hr'
  change √(∑ z ∈ C, gradNormIn (openGraph ω) C u z ^ 2) ≤ √(V * M ^ 2) at hg'
  rw [Real.sqrt_mul hR] at hr'
  rw [Real.sqrt_mul hV.le, Real.sqrt_sq hM] at hg'
  have hfactor := mul_le_mul hr' hg' (Real.sqrt_nonneg _) (by positivity)
  have hsmall : ∑ x ∈ A, |D x| ≤ V * (L * M) * J := by
    refine hlow.trans ?_
    calc
      _ ≤ c₀ * ((√R * √V) * (√V * M)) + (N : ℝ) * (G * V * M) := by
        have h := add_le_add (mul_le_mul_of_nonneg_left hfactor hc₀)
          (le_refl ((N : ℝ) * (G * V * M)))
        convert h using 1 <;> (first | rfl | ring)
      _ = c₀ * √R * (V * M) + (N : ℝ) * (G * V * M) := by
        rw [show (√R * √V) * (√V * M) = √R * (√V ^ 2) * M by ring, Real.sq_sqrt hV.le]
        ring
      _ ≤ (c₀ * √R + G) * (N : ℝ) * (V * M) := by
        have hh : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have h := mul_le_mul_of_nonneg_right hh
          (show 0 ≤ c₀ * √R * (V * M) by positivity)
        linarith only [h]
      _ = _ := by dsimp [J, J₀]; field_simp
  have hHLM : 0 ≤ H * L * M := by positivity
  have hbig := sum_abs_sub_cubeAverage_partitionAnchor_rpow_le hd hp U hU A B hA hBU hN hB
    (fun x => u x - a) hHLM hP hhigh hpart
  have htranslate (x : Vertex d) :
      (u x - a) - cubeAverage N (fun y => u (partitionAnchor ω y) - a) x = D x := by
    rw [cubeAverage_sub_const hN w a x]
    dsimp only [D]
    ring
  have hlarge : ∑ x ∈ A, |D x| ^ b ≤ V * (L * M) ^ b * K₀ := by
    simp only [htranslate] at hbig
    refine hbig.trans_eq ?_
    have e : H * L * M = H * (L * M) := by ring
    rw [e, Real.mul_rpow hH (mul_nonneg hL.le hM)]
    dsimp only [K₀, b]
    ring
  have hres := sum_sq_div_le_of_sum_abs_and_rpow A D hb hV (show 0 ≤ L * M by positivity)
    (show 0 ≤ J by dsimp [J]; positivity) hK₀ hsmall hlarge
  change (∑ x ∈ A, D x ^ 2) / V ≤
    J₀ ^ θ * K₀ ^ (1 - θ) * (L * M) ^ 2 * ((N : ℝ) / L) ^ θ
  refine hres.trans_eq ?_
  change (L * M) ^ 2 * (J₀ * ((N : ℝ) / L)) ^ θ * K₀ ^ (1 - θ) = _
  rw [Real.mul_rpow hJ₀ (by positivity)]
  ring

end Rigidity.Proofs.Regularity
