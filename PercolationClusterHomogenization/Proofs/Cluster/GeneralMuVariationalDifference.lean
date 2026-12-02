import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeVariations

/-!
# Energy of the difference of variational solutions

Subtracting two first variations on the same cluster bounds their normalized
energy discrepancy by the squared dual norm of the difference of the pairings.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d}

/-- A difference bound for the normalized linear pairings gives an energy
bound on the difference of two variational solutions. -/
theorem bilinForm_sub_self_div_le_sq_of_variational_difference
    {M : Type*} [AddCommGroup M] [Module ℝ M]
    (form : LinearMap.BilinForm ℝ M) (Harmonic : Submodule ℝ M)
    (hsym : ∀ u v, form u v = form v u) (hpos : ∀ u, 0 ≤ form u u)
    {V : ℝ} (hV : 0 < V) {u v : M} (hu : u ∈ Harmonic) (hv : v ∈ Harmonic)
    {f g : M → ℝ}
    (hf : ∀ w ∈ Harmonic, form w u = f w)
    (hg : ∀ w ∈ Harmonic, form w v = g w)
    {A : ℝ} (hA : 0 ≤ A)
    (hdiff : ∀ w ∈ Harmonic, (f w - g w) / V ≤ A * √(form w w / V)) :
    form (u - v) (u - v) / V ≤ A ^ 2 := by
  have hsub : u - v ∈ Harmonic := Harmonic.sub_mem hu hv
  have hform : form (u - v) (u - v) = f (u - v) - g (u - v) := by
    rw [LinearMap.map_sub₂, hsym u (u - v), hsym v (u - v),
      hf _ hsub, hg _ hsub]
  let e := form (u - v) (u - v) / V
  have he₀ : 0 ≤ e := div_nonneg (hpos _) hV.le
  have h := hdiff _ hsub
  rw [← hform] at h
  change e ≤ A * √e at h
  change e ≤ A ^ 2
  by_cases he : 0 < e
  · have hr : 0 < √e := Real.sqrt_pos.2 he
    have hs : (√e) ^ 2 = e := Real.sq_sqrt he₀
    have hb : √e ≤ A := (mul_le_mul_iff_left₀ hr).1 (by nlinarith only [h, hs])
    rw [← hs]
    exact (sq_le_sq₀ hr.le hA).2 hb
  · exact (le_of_not_gt he).trans (sq_nonneg A)

/-- An upper bound on the normalized difference of the pairings in the energy
seminorm gives a bound on the normalized energy of the difference of the solutions. -/
theorem cubeForm_sub_self_div_le_sq_of_variational_difference
    {u v : CubeFun ω U} (hu : u ∈ cubeHarmonic ω U) (hv : v ∈ cubeHarmonic ω U)
    {f g : CubeFun ω U → ℝ}
    (hf : ∀ w ∈ cubeHarmonic ω U, cubeForm ω U w u = f w)
    (hg : ∀ w ∈ cubeHarmonic ω U, cubeForm ω U w v = g w)
    {A : ℝ} (hA : 0 ≤ A)
    (hdiff : ∀ w ∈ cubeHarmonic ω U,
      (f w - g w) / U.latticeVolume ≤ A * √(cubeForm ω U w w / U.latticeVolume)) :
    cubeForm ω U (u - v) (u - v) / U.latticeVolume ≤ A ^ 2 :=
  bilinForm_sub_self_div_le_sq_of_variational_difference (cubeForm ω U) (cubeHarmonic ω U)
    cubeForm_symm cubeForm_self_nonneg U.latticeVolume_pos hu hv hf hg hA hdiff

end Rigidity.Percolation
