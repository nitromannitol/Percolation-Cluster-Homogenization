/-
Ported from EllipticRegularityLean, PDEFoundation/Ambient/Basic.lean,
revision 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002.
https://github.com/scottnarmstrong/EllipticRegularityLean
Licensed under the Apache License, Version 2.0.
Changes: adjusted import paths for this project and its Mathlib version.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Basic

/-!
# Ambient carriers

The common finite-dimensional carriers used by the PDE libraries. The
inherited norm on `Vec d` is the finite-product supremum norm; Euclidean
quadratic structure is defined explicitly in `PercolationClusterHomogenization.Proofs.Continuum.Gehring.Ambient.EuclideanNorm`.
-/

@[expose] public section

namespace PDE

/-- The native coordinate model of `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Real `d × d` matrices acting on project vectors. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

end PDE
