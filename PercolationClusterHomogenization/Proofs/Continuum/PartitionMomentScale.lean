import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms

/-!
# A partition moment scale for continuum estimates

Above a stretched-exponential random scale, the partition into good cubes resolves the
centred triadic cube and its local partition-size moment is bounded.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Continuum

/-- A single scale controls both resolution and the local partition-size moment. -/
theorem exists_partitionMomentScale {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) {τ : ℝ} (hτ : 1 ≤ τ) :
    ∃ s H : ℝ, 0 < s ∧ 1 ≤ H ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 1 ≤ M ω) ∧
        IsOsBond d p M s H ∧
        ∀ᵐ ω ∂latticeBondLaw d p, PartitionEvent ω ∧ ∀ m : ℕ, M ω ≤ (3 : ℝ) ^ m →
          PartitionResolved ω ⟨m, 0⟩ ∧
            (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
              ((3 : ℝ) ^ (partitionCube ω x).scale) ^ τ) / (3 : ℝ) ^ (d * m) ≤ H := by
  obtain ⟨s, C, hs, hC, M, hmeas, _, htail, hscale⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_holds hd hpc τ hτ
  let M' : Configuration d → ℝ := fun ω => max (M ω) 1
  let θ : ℝ := max C (1 * (3 : ℝ) ^ (1 / s)) * (4 : ℝ) ^ (1 / s)
  let H : ℝ := max (max C 1) θ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hmeas' : Measurable M' := hmeas.max measurable_const
  have htail' : IsOsBond d p M' s θ :=
    Rigidity.Proofs.S2.IsOsBond.max hs hC (by positivity) hmeas measurable_const htail
      (Rigidity.Proofs.S2.isOsBond_const (d := d) (p := p) one_pos hs)
  refine ⟨s, H, hs, (le_max_right C 1).trans (le_max_left _ _), M', hmeas',
    fun ω => le_max_right _ _, ?_, ?_⟩
  · exact Rigidity.Proofs.S2.IsOsBond.mono_scale hs hθ (le_max_right _ _) hmeas' htail'
  · filter_upwards [ae_partitionEvent hd hpc, hscale] with ω hP hω
    refine ⟨hP, ?_⟩
    intro m hm
    have hm' : M ω ≤ (3 : ℝ) ^ m := (le_max_left _ _).trans hm
    obtain ⟨hmoment, hsize⟩ := hω m hm'
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hden : (0 : ℝ) < d + τ := by linarith
    have hratio : (d : ℝ) / (d + τ) ≤ 1 := (div_le_one₀ hden).2 (by linarith)
    have hexp : (d : ℝ) * m / (d + τ) ≤ m := by
      calc
        _ = ((d : ℝ) / (d + τ)) * m := by ring
        _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
        _ = _ := one_mul _
    refine ⟨?_, ?_⟩
    · intro x hx
      have hpows : (3 : ℝ) ^ (partitionCube ω x).scale ≤ (3 : ℝ) ^ m := by
        calc
          _ ≤ (3 : ℝ) ^ ((d : ℝ) * m / (d + τ)) := hsize x hx
          _ ≤ (3 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = _ := Real.rpow_natCast _ _
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hpows
    · rw [← pow_mul, mul_comm] at hmoment
      exact hmoment.trans ((le_max_left C 1).trans (le_max_left _ _))

end Rigidity.Continuum
