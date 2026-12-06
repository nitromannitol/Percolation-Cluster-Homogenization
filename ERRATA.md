# Errata to Armstrong and Dario

This file records the places where the printed text of

> Scott Armstrong and Paul Dario, *Elliptic regularity and quantitative homogenization on percolation
> clusters*, Communications on Pure and Applied Mathematics 71(9) (2018), 1717–1849;
> [arXiv:1609.09431](https://arxiv.org/abs/1609.09431)

cannot be formalized as printed, together with the corrected reading that the library proves. Line numbers are those
of the arXiv v2 LaTeX source. Each correction is the reading supported by the paper's own proofs; the correspondence
of each result with the paper is in [CORRESPONDENCE.md](CORRESPONDENCE.md).

## E1. The energy bound (1.14) of Theorem 1

**Printed** (AD18.tex:446–447, display `e.homogbnd`):
`⨍_{□_m} |∇u_hom|² ≤ |□_m|⁻¹ Σ_{x ∈ 𝒞_*(□_m)} |∇u 1_{a ≠ 0}|^p(x)`, for the exponent `p > 2` fixed in Theorem 1
(AD18.tex:430; it is called `p'` in the Lean statements): the right side is the mean of the `p`-th power of the open
gradient, with coefficient one.

**Problem.** The printed (1.14) cannot hold together with (1.15). Apply both to `t u` for `t > 0`. The right side of
(1.14) is `t^p` times that of `u` and `p > 2`, so the energy of the homogenized solution of `t u`, divided by `t²`,
tends to zero as `t → 0`; divided by `t`, that solution approaches a constant on the central half of the cube. Then
(1.15), which is homogeneous of degree one, bounds the distance of `u` from a constant on the central half of the cube
by `C 3^{(1−α)m} M`, which fails for `u(x) = x₁` on the fully open lattice once `m` is large.

**Correction.** The right side of (1.14) is `C M²` with `M = (|□_m|⁻¹ Σ_{x ∈ 𝒞_*(□_m)} |∇u 1_{a ≠ 0}|^p(x))^{1/p}`,
the quantity defined in the proof (AD18.tex:4064–4067), homogeneous of degree two like the left side. This is what the
proof of Theorem 1 gives: it controls the datum by `C M` (Lemma 6.4 (iii), AD18.tex:4245–4248) and the homogenized
solution by its datum through the Dirichlet principle (the same bound is used at AD18.tex:5183–5191).

**In the library.** The continuum exports `Rigidity.Dirichlet.cubeContinuumHomogenizationError_holds` and
`Rigidity.Conductance.envCubeContinuumHomogenizationError_holds`, and the lattice exports
`Rigidity.Dirichlet.cubeHomogenizationError_holds` and `Rigidity.Conductance.envCubeHomogenizationError_holds`, prove
(1.14) in the corrected form `3^{−dm} E(u_hom) ≤ C M²`, where `E(u_hom)` is `∫ |∇u_hom|²` for the continuum exports and
the energy of `u_hom` on the edges of the cube for the lattice exports, and `M` is as above with `p` written `p'`.

## E2. The inner product of vector fields

**Printed** (AD18.tex:311–313): `⟨F, G⟩_U := Σ_{x, y ∈ U, x ∼ y} F(x, y) G(x, y)`, a sum over ordered pairs without a
factor `1/2`. The display that follows (AD18.tex:318–320) writes the Dirichlet form in this notation as
`⟨∇u, a∇v⟩_U = (1/2) Σ_{x, y ∈ U, x ∼ y} (u(x) − u(y)) a({x, y}) (v(x) − v(y))`, with the factor `1/2`.

**Problem.** The two displays disagree by a factor `2`: by the first, `⟨∇u, a∇v⟩_U` is the sum over ordered pairs
without `1/2`. In Definition 4.1 (AD18.tex:1743–1751) `ν(U, p)` uses both the Dirichlet form and the flux
`⟨p, a∇v⟩`; with the flux of line 311 and the form of line 320 the maximizer doubles and `ν` is multiplied by `4`, so
Definition 5.1 would give `4 ā`, for instance `4 I` instead of `I` for the fully open lattice. (If the form were also
read from line 311, without the factor `1/2`, `ν` and `ā` would be multiplied by `2`.)

**Correction.** `⟨F, G⟩_U := (1/2) Σ_{x, y ∈ U, x ∼ y} F(x, y) G(x, y)`, each edge of `U` counted once. This is
consistent with line 320 and with the paper's characterizations of `ν` by the affine boundary condition and by the
cell problem (AD18.tex:1798–1805, 1851–1860) and with Definition 5.1 (AD18.tex:2684–2694).

**In the library.** The Dirichlet forms `cubeForm`, `envForm` and the flux pairings `cubeFluxPairing`, `envFlux` carry
the factor `1/2` over ordered pairs. The file `Proofs/Conductance/FluxConvention.lean` proves that the flux counts
each edge once and that, with this convention, the homogenized matrix of the fully open lattice is the identity.
