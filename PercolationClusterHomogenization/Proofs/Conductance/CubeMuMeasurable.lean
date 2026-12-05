import PercolationClusterHomogenization.Proofs.Conductance.CubeTools
import PercolationClusterHomogenization.Proofs.Conductance.Measurability
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuMeasurable

/-!
# Measurability of the weighted cube `μ` on resolved cubes

On the partition event and for a resolved triadic cube `V`, `μ(V, q)` of the closure agrees with the
weighted cube formula `envCubeMu` (`envMu_eq_envCubeMu`), and `1_P μ` of the closure is measurable
(`measurable_envMu_indicator`). The event that the partition exists and resolves `V` is the
preimage under `openEdges` of the unit one (`measurableSet_partitionEvent_resolved`). Hence
`1{P, V resolved} (-μ(V, q))` is measurable.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped ENNReal Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The event that the partition exists and resolves `V` is measurable for the environment. -/
theorem measurableSet_envPartitionEvent_resolved (V : TriadicCube d) :
    MeasurableSet {a : Environment d lam |
      PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V} :=
  measurable_openEdges (measurableSet_partitionEvent_resolved V)

/-- **Measurability of the weighted cube `μ`.** The quantity
`1{partition event, V resolved} · (-μ(V, q))` is measurable. -/
theorem measurable_envCubeMu_indicator [NeZero d] (V : TriadicCube d) (q : Fin d → ℝ) :
    Measurable fun a : Environment d lam =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        ENNReal.ofReal (-envCubeMu a V q) else 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hmeas : Measurable fun a : Environment d lam =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        ENNReal.ofReal (-(if PartitionEvent (openEdges a) then
          envMu a V.toIntegerCube.vertices q else 0)) else 0 :=
    Measurable.ite (measurableSet_envPartitionEvent_resolved (lam := lam) V)
      (ENNReal.measurable_ofReal.comp (measurable_envMu_indicator (lam := lam) V q).neg)
      measurable_const
  convert hmeas using 2 with a
  by_cases h : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
  · simp only [h, if_true]
    rw [envMu_eq_envCubeMu hd h.1 h.2]
  · simp only [h, if_false]

end Rigidity.Conductance
