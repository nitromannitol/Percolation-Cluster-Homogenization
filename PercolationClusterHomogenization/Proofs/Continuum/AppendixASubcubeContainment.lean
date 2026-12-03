import PercolationClusterHomogenization.Proofs.Continuum.AppendixASubcubeGradientLimit
import PercolationClusterHomogenization.Proofs.Multiscale.Cube

/-!
# Containment of physical subcubes

The physical subcubes indexed by the triadic lattice cube lie in the parent cube.
-/

open MeasureTheory Set LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.Multiscale

namespace PercolationClusterHomogenization.Continuum

/-- A triadically indexed physical subcube is contained in its parent cube. -/
theorem appendixAPhysicalSubcube_subset_appendixACube {d k m : ℕ} (hkm : k ≤ m)
    {j : Vertex d} (hj : j ∈ cube (m - k) (0 : Vertex d)) :
    appendixAPhysicalSubcube d k j ⊆ appendixACube d m := by
  rintro y ⟨x, hx, rfl⟩ i
  have hj' := (mem_cube_iff (m - k) (0 : Vertex d) j).mp hj i
  simp only [Pi.zero_apply, mul_zero, sub_zero, abs_mul,
    abs_of_pos (by norm_num : (0 : ℤ) < 2)] at hj'
  have hjint : 2 * |j i| + 1 ≤ (3 : ℤ) ^ (m - k) := by omega
  have hjreal : 2 * |(j i : ℝ)| + 1 ≤ (3 : ℝ) ^ (m - k) := by
    exact_mod_cast hjint
  have hp : 0 < (3 : ℝ) ^ k := by positivity
  have hpow : (3 : ℝ) ^ m = (3 : ℝ) ^ k * (3 : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkm]
  have hx' := hx i
  change |x i + (3 : ℝ) ^ k * (j i : ℝ)| < (3 : ℝ) ^ m / 2
  rw [hpow]
  have hb := mul_le_mul_of_nonneg_left hjreal hp.le
  have ht := abs_add_le (x i) ((3 : ℝ) ^ k * (j i : ℝ))
  rw [abs_mul, abs_of_pos hp] at ht
  nlinarith

/-- Weak coordinate gradients are integrable on each contained physical subcube. -/
theorem WeakW1.integrableOn_grad_appendixAPhysicalSubcube {d k m : ℕ}
    (u : WeakW1 (appendixACube d m) 2) (hkm : k ≤ m)
    {j : Vertex d} (hj : j ∈ cube (m - k) (0 : Vertex d)) (i : Fin d) :
    IntegrableOn (u.grad i) (appendixAPhysicalSubcube d k j) := by
  haveI : IsFiniteMeasure (volume.restrict (appendixACube d m)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_appendixACube]; simp [cubeNormalization]⟩
  have hi : IntegrableOn (u.grad i) (appendixACube d m) :=
    (u.grad_memLp i).integrable (by norm_num)
  exact hi.mono_set (appendixAPhysicalSubcube_subset_appendixACube hkm hj)

end PercolationClusterHomogenization.Continuum
