import PercolationClusterHomogenization.Proofs.Regularity.TensorPolynomialGridPerturbation
import PercolationClusterHomogenization.Proofs.Regularity.ClusterPolynomialSample

/-!
# Evaluation on a perturbed grid sampled from the cluster

The density in triadic cubes supplies points near the rescaled tensor grid at which
polynomial values are bounded by the normalized cluster norm.
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- A lower density bound in cubes gives a coefficient estimate for polynomials on the cluster. -/
theorem exists_tensorPolynomialEval_le_componentBallL2 (d k : ℕ) :
    ∃ B K : ℝ, 1 ≤ B ∧ 0 < K ∧ ∀ {ω : Configuration d}
      (C : OpenComponent ω) {κ M R : ℝ}, 0 < κ → B * max M 1 ≤ R →
      (∀ (m : ℕ) (j : Vertex d), M ≤ (3 : ℝ) ^ m →
        (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
          (latticeEuclideanEmbedding 0) < ((3 : ℝ) ^ m) ^ 2) →
        κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C 0 (((3 : ℝ) ^ m) ^ 2) m j).card) →
      ∀ c : (Fin d → Fin (k + 1)) → ℝ, ‖c‖ ≤ K / Real.sqrt κ *
        componentBallL2 C 0 R (fun x => tensorPolynomialEval c (fun i => (x.val i : ℝ) / R)) := by
  classical
  let I := Fin d → Fin (k + 1)
  let q : ℝ := 4 * (Real.sqrt d + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  let t : Fin (k + 1) → ℝ := fun j => (j.val : ℝ) / (q * ((k : ℝ) + 1))
  have ht : Function.Injective t := by
    intro j l h
    apply Fin.ext
    dsimp only [t] at h
    have hne : q * ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [div_left_inj' hne] at h
    exact_mod_cast h
  have htval (j : Fin (k + 1)) : |t j| ≤ 1 / q := by
    dsimp only [t]
    rw [abs_of_nonneg (by positivity)]
    have hj : (j.val : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (Nat.le_of_lt j.isLt)
    calc
      _ ≤ ((k : ℝ) + 1) / (q * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hj (by positivity)
      _ = _ := by field_simp
  obtain ⟨ε, K₀, hε, hK₀, hgrid⟩ := exists_tensorPolynomialGrid_perturbation (d := d) t ht
  let a : ℝ := min ε 1 / q
  have ha : 0 < a := div_pos (lt_min hε one_pos) hq
  have hsmall : Real.sqrt d * a ≤ min ε 1 / 4 := by
    calc
      _ ≤ (Real.sqrt d + 1) * a := by gcongr; linarith
      _ = _ := by dsimp only [a, q]; field_simp
  have hda : Real.sqrt d * a ≤ 1 / 4 :=
    hsmall.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hεa : Real.sqrt d * a ≤ ε := hsmall.trans
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans
      (div_le_self hε.le (by norm_num)))
  let B := max (3 / a) (max ((3 / a) ^ 2) 1)
  let K := K₀ / Real.sqrt ((a / 15) ^ d)
  have hB : 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨B, K, hB, hK, ?_⟩
  intro ω C κ M R hκ hBR hcube c
  have hR_B : B ≤ R := (le_mul_of_one_le_right (zero_le_one.trans hB) (le_max_right _ _)).trans hBR
  have hR : 1 ≤ R := hB.trans hR_B
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hRR : (3 / a) ^ 2 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_B
  have h3R : 3 ≤ R * a := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hR_B)
  have haR : 1 ≤ a * R := by nlinarith only [h3R]
  have hMR : M ≤ a * R / 3 := by
    have h := (mul_le_mul_of_nonneg_right (le_max_left (3 / a) _) (by positivity :
      0 ≤ max M 1)).trans hBR
    have hh := mul_le_mul_of_nonneg_left h ha.le
    have he : a * (3 / a * max M 1) = 3 * max M 1 := by field_simp
    rw [he] at hh
    linarith only [le_max_left M 1, hh]
  let f : C → ℝ := fun x => tensorPolynomialEval c (fun i => (x.val i : ℝ) / R)
  let w (b : I) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => R * t (b i))
  have hw (b : I) : dist (w b) (latticeEuclideanEmbedding 0) ≤ R / 2 := by
    rw [dist_comm]
    have hdist := dist_latticeEuclideanEmbedding_le (y := (0 : Vertex d)) (w := w b)
      (a := R / q) (by positivity) (fun i => by
        change |(((0 : Vertex d) i : ℤ) : ℝ) - R * t (b i)| ≤ R / q
        rw [Pi.zero_apply, Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hR0]
        exact (mul_le_mul_of_nonneg_left (htval (b i)) hR0.le).trans_eq (by ring))
    calc
      _ ≤ Real.sqrt d * (R / q) := hdist
      _ ≤ (Real.sqrt d + 1) * (R / q) := by gcongr; linarith
      _ = R / 4 := by dsimp only [q]; field_simp
      _ ≤ R / 2 := by linarith
  have hx (b : I) := exists_componentEuclideanBall_sample_of_cubeDensity C 0 hκ ha hda
    hR haR hMR hRR hcube (hw b) f
  choose x hx hnear hval using hx
  let y : I → Fin d → ℝ := fun b i => ((x b).val i : ℝ) / R
  have hy (b : I) (i : Fin d) : |y b i - t (b i)| ≤ ε := by
    have hi := PiLp.norm_apply_le (latticeEuclideanEmbedding (x b).val - w b) i
    change |((x b).val i : ℝ) - R * t (b i)| ≤
      ‖latticeEuclideanEmbedding (x b).val - w b‖ at hi
    rw [← dist_eq_norm] at hi
    have hεR : dist (latticeEuclideanEmbedding (x b).val) (w b) ≤ ε * R :=
      (hnear b).trans (mul_le_mul_of_nonneg_right hεa hR0.le)
    have he : y b i - t (b i) = (((x b).val i : ℝ) - R * t (b i)) / R := by
      dsimp only [y]
      field_simp
    rw [he, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    exact hi.trans hεR
  have hvalues : ‖fun b => tensorPolynomialEval c (y b)‖ ≤
      (Real.sqrt (κ * (a / 15) ^ d))⁻¹ * componentBallL2 C 0 R f := by
    have hnonneg : 0 ≤ componentBallL2 C 0 R f := componentBallL2_nonneg _ _ _ _
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro b
    rw [Real.norm_eq_abs]
    exact hval b
  calc
    _ ≤ K₀ * ‖fun b => tensorPolynomialEval c (y b)‖ := hgrid y hy c
    _ ≤ K₀ * ((Real.sqrt (κ * (a / 15) ^ d))⁻¹ * componentBallL2 C 0 R f) :=
      mul_le_mul_of_nonneg_left hvalues hK₀.le
    _ = _ := by
      rw [Real.sqrt_mul hκ.le]
      dsimp only [K]
      have hκsqrt : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
      have hasqrt : Real.sqrt ((a / 15) ^ d) ≠ 0 := (show 0 < Real.sqrt ((a / 15) ^ d) by
        positivity).ne'
      field_simp [hκsqrt, hasqrt]
      ring

end Rigidity.Proofs.Regularity
