import PercolationClusterHomogenization.Proofs.Regularity.MesoscopicNewton
import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumPolynomial
import PercolationClusterHomogenization.Proofs.Regularity.ClusterNewtonComparison
import PercolationClusterHomogenization.Proofs.Regularity.ClusterPolynomialComparison

/-!
# Cluster excess over continuum harmonic polynomials

The cluster-to-lattice estimate is transferred to the continuum polynomial family
using the factorial-normalized coefficient correspondence.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

variable {d : ℕ}

/-- Mesoscopic excess decay over the continuum harmonic polynomials above an enlarged scale. -/
theorem exists_mesoscopicContinuumPolynomialDecay_of_power [NeZero d] (k : ℕ)
    {A α K K₀ K₁ K₂ κ κ₀ β : ℝ} (hA : 2 ≤ A) (hα : 0 < α) (hα₁ : α ≤ 1) (hαβ : α ≤ β)
    (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hκ : 0 < κ) (hκ₀ : 0 < κ₀) :
    ∃ B D : ℝ, 1 ≤ B ∧ 0 < D ∧ ∀ {ω : Configuration d}
      (hP : PartitionEvent ω) (h : HasUniqueInfiniteOpenComponent ω)
      {X R S : ℝ} (u : uniqueInfiniteComponent h → ℝ),
      let C := uniqueInfiniteComponent h
      let D₀ (r : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)
      let Dk (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
      1 ≤ X → IsHarmonicInBall C R u → CubeHarmonicApproximationAtPower C A α K X β →
      (∀ r : ℝ, X ≤ r → r ≤ R / 2 → D₀ r ≤ K₀ * (r / R) * D₀ R) →
      0 ≤ S → Real.sqrt d * S ≤ R / 4 →
      (∀ y : Vertex d, dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding 0) < R →
        (3 : ℝ) ^ (partitionCube ω y).scale ≤ S) →
      (∑ y ∈ latticeBallPointsD 0 R, (3 : ℝ) ^ (partitionCube ω y).scale ≤ K₁ * R ^ d) →
      (∑ y ∈ latticeBallPointsD 0 R, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ d ≤ K₂ * R ^ d) →
      (∀ t : ℝ, X ≤ t → κ₀ * t ^ d ≤ (componentEuclideanBall C 0 t).card) →
      (∀ (m : ℕ) (j : Vertex d), X ≤ (3 : ℝ) ^ m →
        (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
          (latticeEuclideanEmbedding 0) < ((3 : ℝ) ^ m) ^ 2) →
        κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C 0 (((3 : ℝ) ^ m) ^ 2) m j).card) →
      ∀ r : ℝ, B * X ≤ r → r ≤ R / 2 →
        Dk r ≤ D * (r / R) ^ (k + 1) * Dk R +
          D * r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u := by
  obtain ⟨B₀, L, hB₀, hL, hCompare⟩ := exists_clusterNewtonPolynomialComparison d k hκ hκ₀
  obtain ⟨Z, K', hZ, hK', hCore⟩ := exists_mesoscopicLatticeNewtonDecay_of_power (d := d) k hA hα hα₁ hαβ hK hK₀ hK₁ hK₂ hL.le
  obtain ⟨D, hD, hTransfer⟩ := excessDecay_le_of_basis_change k hα₁ hK₀ hK'.le hL.le
  let B := max Z B₀
  have hB : 1 ≤ B := hZ.trans (le_max_left _ _)
  refine ⟨B, D, hB, hD, ?_⟩
  intro ω hP h X R S u
  dsimp only
  intro hX hu hap hZero hS₀ hS hsize hm₁ hm₂ hcard hcube r hr hrR
  let C := uniqueInfiniteComponent h
  let P := clusterLatticeNewtonHarmonicPoly C k
  let Q := clusterContinuumHarmonicPoly C k
  let F (t : ℝ) := ⨅ w : Q, clusterBallVolumeL2 C t (u - w)
  let W (t : ℝ) := ⨅ w : P, clusterBallVolumeL2 C t (u - w)
  let O (t : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C t (u - fun _ => a)
  have hXB : X ≤ B * X := le_mul_of_one_le_left (zero_le_one.trans hX) hB
  have hrX : X ≤ r := hXB.trans hr
  have hrR' : r ≤ R := by linarith [hX.trans hrX]
  have hr₁ : 1 ≤ r := hX.trans hrX
  have hR₀ : 0 < R := zero_lt_one.trans_le (hr₁.trans hrR')
  have hZR : Z * X ≤ r := (mul_le_mul_of_nonneg_right (le_max_left Z B₀)
    (zero_le_one.trans hX)).trans hr
  have hThreshold (t : ℝ) (ht : B * X ≤ t) : B₀ * max X 1 ≤ t := by
    rw [max_eq_left hX]
    exact (mul_le_mul_of_nonneg_right (le_max_right Z B₀) (zero_le_one.trans hX)).trans ht
  have hComp (t : ℝ) (ht : B * X ≤ t) :=
    hCompare C (hThreshold t ht) (hcard t (hXB.trans ht)) hcube
  have hLip : ∀ (c : (Fin d →₀ ℕ) → ℝ) (a : ℝ),
      (∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0) →
      ∀ y z : Vertex d, (∀ i, |(y i : ℝ)| ≤ R) → (∀ i, |(z i : ℝ)| ≤ R) →
        |latticeNewtonSum k c y - latticeNewtonSum k c z| ≤
          (L / R * clusterBallVolumeL2 C R (fun x => latticeNewtonSum k c x.val - a)) *
            ∑ i, |(y i : ℝ) - (z i : ℝ)| := by
    classical
    intro c a _ y z hy hz
    let b : (Fin d →₀ ℕ) → ℝ := fun j => if j = 0 then a else 0
    have he (x : Vertex d) : latticeNewtonSum k (c - b) x = latticeNewtonSum k c x - a := by
      simp only [latticeNewtonSum_sub, show latticeNewtonSum k b = fun _ => a from
        latticeNewtonSum_const_coeff k a, Pi.sub_apply]
    have hb := (hComp R (hr.trans hrR') (c - b)).2.2 y z hy hz
    simp only [he] at hb
    rw [show latticeNewtonSum k c y - a - (latticeNewtonSum k c z - a) =
      latticeNewtonSum k c y - latticeNewtonSum k c z by ring] at hb
    exact hb
  have hDecay : W r ≤ K' * ((r / R) ^ (k + 1) * W R + r ^ (1 - α) * (O R / R)) :=
    hCore hP h u hX hu hap hZero hS₀ hS hsize hm₁ hm₂ hLip r hZR hrR
  have hPC : clusterConstants C ≤ P := clusterConstants_le_clusterLatticeNewtonHarmonicPoly C k
  have hQC : clusterConstants C ≤ Q := clusterConstants_le_clusterContinuumHarmonicPoly C k
  have hFsmall : F r ≤ (1 + L / r) * W r + L / r * O r := by
    apply clusterExcess_le_of_polynomial_comparison C Q P hQC hPC (by linarith) (by positivity) u
    intro w hw
    obtain ⟨c, hcw, hc⟩ := (mem_clusterLatticeNewtonHarmonicPoly_iff C k w).mp hw
    let p := polynomialOfLatticeNewtonCoefficients k c
    let v : C → ℝ := fun x => eval (fun i => (x.val i : ℝ)) p
    refine ⟨v, ⟨p, totalDegree_polynomialOfLatticeNewtonCoefficients_le k c,
      (polynomialLaplacian_polynomialOfLatticeNewtonCoefficients_eq_zero_iff k c).mpr hc,
      fun _ => rfl⟩, ?_⟩
    rw [show w = fun x => latticeNewtonSum k c x.val from funext hcw]
    exact (hComp r hr c).1
  have hWlarge : W R ≤ (1 + L / R) * F R + L / R * O R := by
    apply clusterExcess_le_of_polynomial_comparison C P Q hPC hQC hR₀.le (by positivity) u
    rintro w ⟨p, hp, hΔp, hw⟩
    let c := polynomialFactorialCoefficients p
    have he : polynomialOfLatticeNewtonCoefficients k c = p :=
      polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients k p hp
    let v : C → ℝ := fun x => latticeNewtonSum k c x.val
    have hv : v ∈ P := (mem_clusterLatticeNewtonHarmonicPoly_iff C k v).2
      ⟨c, fun _ => rfl, (polynomialLaplacian_polynomialOfLatticeNewtonCoefficients_eq_zero_iff k c).mp
        (by rw [he]; exact hΔp)⟩
    refine ⟨v, hv, ?_⟩
    rw [show w = fun x => eval (fun i => (x.val i : ℝ)) p from funext hw, ← he]
    exact (hComp R (hr.trans hrR') c).2.1
  have hFinal := hTransfer hr₁ hrR' (show 0 ≤ F R from le_ciInf fun _ => Real.sqrt_nonneg _)
    (show 0 ≤ W r from le_ciInf fun _ => Real.sqrt_nonneg _) (clusterBallVolumeL2_iInf_nonneg C R u)
    hFsmall hWlarge hDecay (hZero r hrX hrR)
  have hO : O R ≤ clusterBallVolumeL2 C R u := by
    have h := clusterBallVolumeL2_iInf_le C R u 0
    rw [show (fun _ : C => (0 : ℝ)) = 0 from rfl, sub_zero] at h
    exact h
  have herror : r ^ (1 - α) * (O R / R) ≤
      r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u := by
    have hr₀ := zero_lt_one.trans_le hr₁
    rw [sub_eq_add_neg, Real.rpow_add hr₀, Real.rpow_one]
    calc
      _ ≤ r * r ^ (-α) * (clusterBallVolumeL2 C R u / R) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hO hR₀.le) (by positivity)
      _ = _ := by ring
  calc
    F r ≤ D * ((r / R) ^ (k + 1) * F R + r ^ (1 - α) * (O R / R)) := hFinal
    _ ≤ D * ((r / R) ^ (k + 1) * F R + r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) hD.le
    _ = _ := by ring

/-- Mesoscopic excess decay over the continuum harmonic polynomials above an enlarged scale. -/
theorem exists_mesoscopicContinuumPolynomialDecay [NeZero d] (k : ℕ)
    {A α K K₀ K₁ K₂ κ κ₀ : ℝ} (hA : 2 ≤ A) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hκ : 0 < κ) (hκ₀ : 0 < κ₀) :
    ∃ B D : ℝ, 1 ≤ B ∧ 0 < D ∧ ∀ {ω : Configuration d}
      (hP : PartitionEvent ω) (h : HasUniqueInfiniteOpenComponent ω)
      {X R S : ℝ} (u : uniqueInfiniteComponent h → ℝ),
      let C := uniqueInfiniteComponent h
      let D₀ (r : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)
      let Dk (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
      1 ≤ X → IsHarmonicInBall C R u → CubeHarmonicApproximationAt C A α K X →
      (∀ r : ℝ, X ≤ r → r ≤ R / 2 → D₀ r ≤ K₀ * (r / R) * D₀ R) →
      0 ≤ S → Real.sqrt d * S ≤ R / 4 →
      (∀ y : Vertex d, dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding 0) < R →
        (3 : ℝ) ^ (partitionCube ω y).scale ≤ S) →
      (∑ y ∈ latticeBallPointsD 0 R, (3 : ℝ) ^ (partitionCube ω y).scale ≤ K₁ * R ^ d) →
      (∑ y ∈ latticeBallPointsD 0 R, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ d ≤ K₂ * R ^ d) →
      (∀ t : ℝ, X ≤ t → κ₀ * t ^ d ≤ (componentEuclideanBall C 0 t).card) →
      (∀ (m : ℕ) (j : Vertex d), X ≤ (3 : ℝ) ^ m →
        (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
          (latticeEuclideanEmbedding 0) < ((3 : ℝ) ^ m) ^ 2) →
        κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C 0 (((3 : ℝ) ^ m) ^ 2) m j).card) →
      ∀ r : ℝ, B * X ≤ r → r ≤ R / 2 →
        Dk r ≤ D * (r / R) ^ (k + 1) * Dk R +
          D * r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u := by
  obtain ⟨B, D, hB, hD, h⟩ :=
    exists_mesoscopicContinuumPolynomialDecay_of_power (d := d) k hA hα hα₁ hα₁ hK hK₀ hK₁ hK₂ hκ hκ₀
  refine ⟨B, D, hB, hD, ?_⟩
  intro ω hP hinf X R S u
  dsimp only
  intro hX hu happ
  exact h hP hinf u hX hu happ.power_one

end Rigidity.Proofs.Regularity
