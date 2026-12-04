import PercolationClusterHomogenization.Proofs.Cluster.JointCenteredFiniteMeyersTransfer
import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersMinimalScales

/-!
# A common scale for the centered finite Meyers partitions

One measurable scale controls the moments and sizes of both centered stopping
partitions. The comparison uses maximal cubes of the auxiliary joint family.
-/

namespace Rigidity.Proofs.Cluster.GeneralDim

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External GeneralDim
open scoped BigOperators Classical ENNReal

variable {d : ℕ}

/-- Both centered stopping partitions have the same stretched-exponential upper scale. -/
theorem exists_jointCenteredFiniteMeyersMinimalScales [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
      ∃ A r θ : ℝ, 0 ≤ A ∧ 0 < r ∧ 0 < θ ∧
        ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
          IsOsBond d p M r θ ∧
          ∀ᵐ ω ∂(latticeBondLaw d p),
            (∀ x : Vertex d, ∃! Q : TriadicCube d,
              x ∈ Q.vertices ∧ Q.IsMaximalStopping (unshiftedCenteredFiniteMeyersGood ε K ω)) ∧
            (∀ x : Vertex d, ∃! Q : TriadicCube d,
              x ∈ Q.vertices ∧ Q.IsMaximalStopping (centeredFiniteMeyersGood ε K ω)) ∧
            ∀ m : ℕ, M ω ≤ 3 ^ m →
              (∑ x ∈ cube m (0 : Vertex d),
                ((3 : ℝ) ^ stoppingScale (unshiftedCenteredFiniteMeyersGood ε K ω) x) ^ t) ≤
                  A * (cube m (0 : Vertex d)).card ∧
              (∑ x ∈ cube m (0 : Vertex d),
                ((3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x) ^ t) ≤
                  A * (cube m (0 : Vertex d)).card ∧
              ∀ x ∈ cube m (0 : Vertex d),
                (3 : ℝ) ^ stoppingScale (unshiftedCenteredFiniteMeyersGood ε K ω) x ≤
                    ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)) ∧
                (3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x ≤
                    ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)) := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, _, C', c', hC', hc', hfail⟩ :=
    exists_jointCenteredFiniteMeyersGood_failure_bound hd hpc
  have hm := measurableSet_jointCenteredFiniteMeyersGood (d := d) (by omega) ε K
  have hloc (T : TriadicCube d) : MeasurableSet[localEdgeSigma T.centeredTriple]
      {ω : Configuration d | T ∉ jointCenteredFiniteMeyersGood ε K ω} :=
    (measurableSet_jointCenteredFiniteMeyersGood_local (by omega) ε K T).compl
  have hpart := (partition_estimates_general (by omega) (latticeBondLaw d p)
    (jointCenteredFiniteMeyersGood ε K) hm hC' hc' hs hfail).1
  refine ⟨ε, K, hε, hK, fun t ht => ?_⟩
  have hα : (0 : ℝ) < (d : ℝ) / (d + t) := by positivity
  obtain ⟨A, r, θ, hA, hr, hθ, M, hMm, hM0, hMos, hM⟩ :=
    exists_cube_minimalScaleLocal (by omega) p (jointCenteredFiniteMeyersGood ε K) hm hloc
      hC' hc' hs hs1 hfail ⌈t⌉₊ hα
  refine ⟨A, r, θ, hA, hr, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hpart, hM] with ω hp hbound
  have he (x : Vertex d) :
      (∃! Q : TriadicCube d, x ∈ Q.vertices ∧
        Q.IsMaximalStopping (unshiftedCenteredFiniteMeyersGood ε K ω)) ∧
      (∃! Q : TriadicCube d, x ∈ Q.vertices ∧
        Q.IsMaximalStopping (centeredFiniteMeyersGood ε K ω)) := by
    obtain ⟨P, ⟨hxP, hP⟩, _⟩ := hp x
    obtain ⟨U, V, hxU, hU, hxV, hV, _, _⟩ :=
      exists_maximalStopping_sides_le_of_mem_stableGood_joint hP.1.1 hxP
    exact ⟨⟨U, ⟨hxU, hU⟩, fun Q hQ =>
      TriadicCube.eq_of_isMaximalStopping_of_mem hQ.2 hU hQ.1 hxU⟩,
      ⟨V, ⟨hxV, hV⟩, fun Q hQ =>
      TriadicCube.eq_of_isMaximalStopping_of_mem hQ.2 hV hQ.1 hxV⟩⟩
  have hu := fun x => (he x).1
  have hv := fun x => (he x).2
  have hle (x : Vertex d) :
      (3 : ℝ) ^ stoppingScale (unshiftedCenteredFiniteMeyersGood ε K ω) x ≤
          TriadicCube.stoppingSize (jointCenteredFiniteMeyersGood ε K ω) x ∧
      (3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x ≤
          TriadicCube.stoppingSize (jointCenteredFiniteMeyersGood ε K ω) x := by
    obtain ⟨P, ⟨hxP, hP⟩, _⟩ := hp x
    obtain ⟨U, V, hxU, hU, hxV, hV, hUP, hVP⟩ :=
      exists_maximalStopping_sides_le_of_mem_stableGood_joint hP.1.1 hxP
    have hu' := (stoppingScale_spec hu x).2 U hxU hU
    have hv' := (stoppingScale_spec hv x).2 V hxV hV
    have huc := congrArg TriadicCube.scale hu'
    have hvc := congrArg TriadicCube.scale hv'
    rw [TriadicCube.stoppingSize_eq_of_mem hxP hP]
    change (3 : ℤ) ^ U.scale ≤ (3 : ℤ) ^ P.scale at hUP
    change (3 : ℤ) ^ V.scale ≤ (3 : ℤ) ^ P.scale at hVP
    simp only at huc hvc
    constructor
    · rw [← huc]
      exact_mod_cast hUP
    · rw [← hvc]
      exact_mod_cast hVP
  refine ⟨hu, hv, fun m hscale => ?_⟩
  obtain ⟨hsum, hsize⟩ := hbound m hscale
  have hmoment (G : Set (TriadicCube d))
      (hG : ∀ x, (3 : ℝ) ^ stoppingScale G x ≤
        TriadicCube.stoppingSize (jointCenteredFiniteMeyersGood ε K ω) x) :
      (∑ x ∈ cube m (0 : Vertex d), ((3 : ℝ) ^ stoppingScale G x) ^ t) ≤
        A * (cube m (0 : Vertex d)).card := by
    refine (Finset.sum_le_sum fun x _ => ?_).trans hsum
    calc
      ((3 : ℝ) ^ stoppingScale G x) ^ t ≤
          (TriadicCube.stoppingSize (jointCenteredFiniteMeyersGood ε K ω) x) ^ t :=
        Real.rpow_le_rpow (by positivity) (hG x) (by linarith)
      _ ≤ TriadicCube.stoppingSize (jointCenteredFiniteMeyersGood ε K ω) x ^ ⌈t⌉₊ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le _ (Nat.le_ceil t)
        exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans (hG x)
  exact ⟨hmoment _ (fun x => (hle x).1), hmoment _ (fun x => (hle x).2),
    fun x hx => ⟨(hle x).1.trans (hsize x hx), (hle x).2.trans (hsize x hx)⟩⟩

end Rigidity.Proofs.Cluster.GeneralDim
