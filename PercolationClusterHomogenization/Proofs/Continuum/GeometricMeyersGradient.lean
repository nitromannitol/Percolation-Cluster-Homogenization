import PercolationClusterHomogenization.Proofs.Continuum.GeometricMeyersComparison

/-!
# Continuum gradient bounds from the common partition

The moment and fractional-size bounds of the common geometric and Meyers partition control
the actual geometric partition used by the mollified continuum datum.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

namespace Rigidity.Continuum

/-- Common-cell bounds imply resolution and a moment bound for the geometric partition. -/
theorem partitionResolved_and_moment_of_geometricMeyers
    {d : ℕ} (hd : 0 < d) {ω : Configuration d} {m : ℕ} {ε C t H : ℝ}
    (ht : 0 ≤ t) (hP : PartitionEvent ω)
    (hQ : ∀ x : Vertex d, ∃! Q : TriadicCube d,
      x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε C ω))
    (hsize : ∀ x ∈ (originCube d m).toIntegerCube.vertices,
      (3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x ≤
        ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)))
    (hmoment : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x) ^ t) /
        ((3 : ℝ) ^ m) ^ d ≤ H) :
    PartitionResolved ω (originCube d m) ∧
      (∑ x ∈ (originCube d m).toIntegerCube.vertices,
        ((3 : ℝ) ^ (partitionCube ω x).scale) ^ t) / ((3 : ℝ) ^ m) ^ d ≤ H := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : (0 : ℝ) < d + t := by linarith
  have hratio : (d : ℝ) / (d + t) ≤ 1 := (div_le_one₀ hden).2 (by linarith)
  have hpow : ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)) ≤ (3 : ℝ) ^ m := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ (3 : ℝ) ^ m from one_le_pow₀ (by norm_num)) hratio)
  constructor
  · intro x hx
    have hx' : x ∈ (originCube d m).toIntegerCube.vertices :=
      ((originCube d m).mem_toIntegerCube_vertices x).2 hx
    have hpows : (3 : ℝ) ^ (partitionCube ω x).scale ≤ (3 : ℝ) ^ m := by
      calc
        _ ≤ (3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x :=
          pow_le_pow_right₀ (by norm_num) (partitionCube_scale_le_geometricMeyers hd ε C hP hQ x)
        _ ≤ ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)) := hsize x hx'
        _ ≤ _ := hpow
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hpows
  · refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)).trans hmoment
    exact Real.rpow_le_rpow (by positivity)
      (pow_le_pow_right₀ (by norm_num) (partitionCube_scale_le_geometricMeyers hd ε C hP hQ x)) ht

/-- The common-partition minimal scale yields the uniform continuum gradient bound for the
mollified datum constructed from the geometric partition. -/
theorem exists_mollifiedBoundaryGradient_geometricMeyers_scale {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {p : ℝ} (hp : 2 < p) (ρ : CellKernel d) :
    ∃ ε C K r θ : ℝ, 0 < ε ∧ 0 ≤ C ∧ 1 ≤ K ∧ 0 < r ∧ 0 < θ ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ IsOsBond d prob M r θ ∧
        ∀ᵐ ω ∂latticeBondLaw d prob, ∃ hP : PartitionEvent ω,
          (∀ x : Vertex d, ∃! Q : TriadicCube d,
            x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε C ω)) ∧
          ∀ m : ℕ, M ω ≤ (3 : ℝ) ^ m →
            ∃ hU : PartitionResolved ω (originCube d m),
              ∀ (u : Vertex d → ℝ) {s : ℝ}, 2 ≤ s → s ≤ (p + 2) / 2 →
                let D := (originCube d m).toIntegerCube.vertices
                let w := cellMollification D (cubeDatum (by omega : 0 < d) hP m hU u) ρ.toFun
                IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
                  ((∫ y in closedCube m, ‖gradient w y‖ ^ s) / ((3 : ℝ) ^ m) ^ d) ^ (1 / s) ≤
                    K * cubeGradNorm ω m p u := by
  let q := (p + 2) / 2
  let t := q * d * (p / (p - q)) + d
  have hq : q < p := by dsimp [q]; linarith
  have ht : 1 ≤ t := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hq' : 0 ≤ q := by dsimp [q]; positivity
    have h0 : 0 ≤ q * d * (p / (p - q)) :=
      mul_nonneg (mul_nonneg hq' (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (sub_nonneg.mpr hq.le))
    exact hd'.trans (le_add_of_nonneg_left h0)
  obtain ⟨ε, C, hε, hC, hscales⟩ := exists_geometricMeyersMinimalScales hd hpc
  obtain ⟨H, r, θ, _, hr, hθ, M, hMm, hM0, hMos, hM⟩ := hscales t ht
  obtain ⟨K, hK, hbound⟩ :=
    exists_normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment
      (by omega : 0 < d) hp (le_max_right H 1) ρ
  refine ⟨ε, C, K, r, θ, hε, hC, hK, hr, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hM] with ω hω
  obtain ⟨hP, hQ, -, hscale⟩ := hω
  refine ⟨hP, hQ, fun m hm => ?_⟩
  obtain ⟨hsum, hsize⟩ := hscale m hm
  have hcard : ((cube m (0 : Vertex d)).card : ℝ) = ((3 : ℝ) ^ m) ^ d :=
    card_cube m (0 : Vertex d)
  have hnorm : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x) ^ t) /
        ((3 : ℝ) ^ m) ^ d ≤ max H 1 := by
    apply (div_le_iff₀ (by positivity)).2
    rw [← cube_zero_eq_vertices, ← hcard]
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hsize' : ∀ x ∈ (originCube d m).toIntegerCube.vertices,
      (3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x ≤
        ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)) := by
    simpa only [← cube_zero_eq_vertices] using hsize
  obtain ⟨hU, hmoment⟩ := partitionResolved_and_moment_of_geometricMeyers
    (by omega : 0 < d) (le_trans zero_le_one ht) hP hQ hsize' hnorm
  exact ⟨hU, fun u s hs hsq => hbound ω hP m hU u hmoment hs hsq⟩

end Rigidity.Continuum
