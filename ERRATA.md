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

The sentence after the theorem (AD18.tex:457), "The first estimate (1.14) just says that the gradient of `u_hom` in
`L^p` is no larger than that of `u` itself", refers to an `L^p` bound on the gradient of `u_hom`, while the left side
of (1.14) is its `L²` mean. With the correction it reads: the first estimate (1.14) says that the gradient of `u_hom` in
`L²` is at most a constant times that of `u` in `L^p`, `(⨍_{□_m} |∇u_hom|²)^{1/2} ≤ C^{1/2} M`.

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

## E3. The crossing cluster of a good cube

**Printed** (AD18.tex:1050): "It follows from Definition 2.6 that, for every good cube `□`, there exists a unique maximal
crossing cluster for `□` which is contained in `□`. We denote this cluster by `𝒞_*(□)`." The same object is used for
the cubes of the partition at AD18.tex:1136. For `U ⊆ ℤᵈ`, with the closure `cl_𝒫(U) := ⋃_{z ∈ U} □_𝒫(z)`
(AD18.tex:1136–1139), `𝒞_*(U)` is "the maximal cluster contained in `cl_𝒫(U)` which contains each of the clusters
`𝒞_*(□_𝒫(z))` for every `z ∈ U`" (AD18.tex:1140). Lemma 2.8 (AD18.tex:1058–1060) gives, for two good cubes `□`, `□'` of
comparable sizes at distance at most `1`, a cluster `𝒞` with `𝒞_*(□) ∪ 𝒞_*(□') ⊆ 𝒞 ⊆ □ ∪ □'`.

**Problem.** The uniqueness fails for the smallest good cubes when `d ≥ 3`. In a cube of size `3` the conditions (i) and
(ii) of Definition 2.6 are empty (the only test cubes are single vertices, and no path in them has diameter at least
`3/10`), and the successors are single vertices, so the cube is good as soon as it has a crossing cluster. In a cube of
size `3` in `d = 3`, open only the edges of the three edge arms at each of two opposite corners: each set of three arms
meets all six faces, and the two sets are disjoint and not joined by open edges, so there are two maximal crossing
clusters.

The cluster `𝒞_*(U)` of AD18.tex:1136–1140 then need not exist, even for a connected `U` and with both the paper's
partition and the library's partition defined. In `d = 3`, let `C = [−1, 1]³ ∩ ℤ³` and let `A` be the seven vertices of
`C` with at least two coordinates equal to `−1` (the three edge arms at `(−1, −1, −1)`). Close the edges of `C` between
`A` and `C ∖ A` and the edge between `(1, −1, −1)` and `(2, −1, −1)`, and open all other edges. Then `A` and `C ∖ A` are
the two crossing clusters of `C`. Every triadic cube of size at least `3` is good: every cube of size `3` has a crossing
cluster; a test cube of Definition 2.6 of size at least `2` is crossed along the coordinate lines on which no other
coordinate equals `−1`, which contain no closed edge; a triadic cube of size at least `9` containing `C` is a cluster
(`A` and `C ∖ A` both have open edges leaving `C`) and contains each of its test cubes that contains a closed edge; the
other triadic cubes of size at least `9` and their test cubes contain no closed edge. So every cube of size at least `3`
is also in `Ḡ`, the cells of the paper's partition are the cubes of size `3`, `C` among them, and those of the
library's partition are the cubes of size `27`.
For `U = {(1, 0, 0), (2, 0, 0)}`, `cl_𝒫(U) = C ∪ C'` with `C' = ([2, 4] × [−1, 1]²) ∩ ℤ³`, and `A` has no open edge to
the rest of `cl_𝒫(U)`, so no cluster contains the crossing clusters of the cells `C` and `C'`; the same holds for the
union `U = C ∪ C'` of the two cells, and for the cluster of Lemma 2.8 for the good cubes `C` and `C'`.

**Correction.** (a) `𝒞_*(□)` is the union of the crossing clusters of `□`. It is the paper's unique maximal crossing
cluster for every well-connected cube of size at least `9`, with the three-quarter cube of erratum E4.

(b) At AD18.tex:1140, `𝒞_*(U)` is the union of the components of `cl_𝒫(U)` (the maximal clusters contained in
`cl_𝒫(U)`) that meet the crossing clusters `𝒞_*(□_𝒫(z))`, `z ∈ U`, of the cells of `U`. Where this union is one
component, it is the paper's cluster of AD18.tex:1140.

(c) Every statement of the paper that uses `𝒞_*(□)` or `𝒞_*(U)` as one cluster is claimed only where that set is one
component: Lemma 2.8 (AD18.tex:1058–1060), where `𝒞_*(□)` and `𝒞_*(□')` lie in one component of `□ ∪ □'`; the inclusion
(2.18) (AD18.tex:1094–1100), for `n ≥ 1`, and the central-child anchor (AD18.tex:1101), which for a cell of size `3` is
replaced by the anchor of AD18.tex:1147; the uniqueness of the optimizers up to an additive constant
(AD18.tex:1753–1765); and the affine boundary values of the maximizer in Lemma 4.3 (AD18.tex:1853–1856). This holds,
almost surely, on every cube at which the library's exports are compared with the paper, the cubes `□_m` above the
random scale of `exists_sourcePartition_bridge`: there `𝒞_*(□_m)` is one component (see below). Two examples:
- On `U = C ∪ C'` of the example above, `𝒞_*(U) = C ∪ C'` by (b). At `p = 0`, both `0` and the indicator `1_A` are in
  `A_*(U)` with energy zero, since every edge between `A` and the rest of `C ∪ C'` is closed, so both are maximizers
  for `ν(U, 0) = 0`. Both satisfy the normalization (AD18.tex:1761–1765), since the anchors of `C` and `C'`, their
  centres `0` and `(3, 0, 0)`, are not in `A`. They do not differ by a constant, and `1_A` is not constant on
  `𝒞_*(U) ∩ ∂cl_𝒫(U)`, which meets both `A` and its complement.
- In `d = 3`, close only the six edges at the origin. Every triadic cube of size at least `3` is good: a cube of
  size `3` has a crossing cluster, and a test cube of size at least `2` is crossed along the coordinate lines that
  avoid the origin; without the origin it is connected by open edges and meets the crossing cluster `□ ∖ {0}` of the
  tested cube `□`, so every open path in it, which avoids the origin, is joined inside it to that cluster.
  Hence the cells of the paper's partition are the cubes of size `3`. For the cell `□_1 = [−1, 1]³ ∩ ℤ³`,
  `𝒞_*(□_1) = □_1 ∖ {0}` and `𝒞_*(□_0) = {0}`, so (2.18) fails at `n = 0`, and `𝒞_*(□_1) ∩ □_0` is empty, so
  AD18.tex:1101 gives no anchor for `□_1`.

**In the library.** `TriadicCube.crossingCluster` is (a): the union of the open components in `□` that meet every face.
On a well-connected cube of scale at least `2` (size at least `9`) it is the open component of the root
(`TriadicCube.IsWellConnectedRoot.crossingCluster_eq`). The inclusion `𝒞_*(□_n(z)) ⊆ 𝒞_*(□_{n+1}(z))` of (2.18) is
`TriadicCube.IsWellConnectedRoot.crossingCluster_child_subset_crossingCluster`
(`Proofs/Partition/CrossingCluster.lean:296–324`), with the hypothesis `(hs : 2 ≤ Q.scale)` on the parent `Q`, that is,
for `n ≥ 1`. `Rigidity.Percolation.sourceClusterVertices` is (b) for the paper's partition and a finite `U`: the
points of `cl_𝒫(U)` joined inside `cl_𝒫(U)` by open edges to a point of the crossing cluster of `□_𝒫(z)` for some
`z ∈ U` (`Proofs/Partition/SourcePartition.lean:72–82`).
`Rigidity.Percolation.sourcePartition_resolved` has the hypotheses `(hU : 2 ≤ U.scale)`,
`(hcell : ∀ z ∈ U.vertices, IsSourceCellAt ω z (sourcePartitionCube ω z))` and
`(hres : ∀ z ∈ U.vertices, (sourcePartitionCube ω z).scale ≤ U.scale)`: `U` is a triadic cube of size at least `9`
containing the cell of the paper's partition at each of its points. It proves that `cl_𝒫(U) = U`, that the crossing
cluster of `U` is nonempty and any two of its points are joined by open edges inside it, and that
`sourceClusterVertices` of `U` is the crossing cluster of `U` (`crossingClusterVertices ω U`). The hypothesis
`2 ≤ U.scale` cannot be dropped: the cube `C` above contains the cell of each of its points, and its crossing cluster is
not connected. The random-scale bridge `Rigidity.Percolation.exists_sourcePartition_bridge` applies
`sourcePartition_resolved` to the cubes `□_m`: there is a random scale `X` with an exponential moment such that almost
surely, for every `m` with `X ≤ 3^m`, `□_m` is resolved by both partitions, `cl_𝒫(□_m) = □_m`, and `𝒞_*(□_m)` is one
component, the crossing cluster of `□_m`.

## E4. The three-quarter cube

**Printed** (AD18.tex:408): for a cube `□` and `r > 0`, `r□` is "the cube with size `⌊r size(□)⌋` and having the same
center as `□`". Definition 2.6 (i) uses `3/4 □` (AD18.tex:1032).

**Problem.** For a triadic cube `□_m(z)` with `m ≥ 1`, the center `z` is a lattice point and `⌊3^{m+1}/4⌋` is even, so no
cube of lattice points of that size has center `z`: the printed definition forces a rounding and does not fix it. The
same line calls `z` the center of `z + [0, N)^d`, which is its corner; read that way, `3/4 □` is a corner cube, and
Lemma 2.7 fails for `𝔭 < 1`: a test cube meeting `□` only at a corner vertex of `□` requires that vertex in the crossing
cluster, and it is isolated with probability at least `(1 − 𝔭)^{2d}`.

**Correction.** `3/4 □` is the cube of size `⌊3 size(□)/4⌋` whose lower corner is obtained by rounding half its size down
from the center of `□`, that is, the centered cube shifted down by one half.

**In the library.** `TriadicCube.threeQuarterCube` is this cube; both the library's good cubes `TriadicCube.goodCubes` and
the paper's `TriadicCube.sourceGoodCubes` use it.

## E5. The test functions of `A_*(U)`

**Printed** (AD18.tex:1721–1732): `A_*(U) := {u : 𝒞_*(U) → ℝ : −∇·a∇u(x) = 0 for every x ∈ 𝒞_*(U) ∖ ∂cl_𝒫(U)}`
(line 1723), and `u ∈ A_*(U) ⟺ ⟨∇w, a∇u⟩_U = 0 for every w ∈ 𝒞_0(U)` (display `e.Avarchar`, lines 1726–1731), "where
`𝒞_0(U)` denotes the set of functions `w : 𝒞_*(U) → ℝ` equal to `0` on `𝒞_*(U) ∩ cl_𝒫(U)`" (line 1732).

**Problem.** Since `𝒞_*(U) ⊆ cl_𝒫(U)`, a function of `𝒞_0(U)` vanishes on all of `𝒞_*(U)`, so `𝒞_0(U) = {0}` and the
displayed characterization holds for every function `u : 𝒞_*(U) → ℝ`. Moreover, the pairing `⟨·, ·⟩_U` at line 1730 sums
over the edges with both endpoints in `U` (AD18.tex:287–320), while `w` and `u` are functions on `𝒞_*(U)`. For the fully
open unit-conductance lattice and `U = {0}`, the cell of `0` has size `3`, so `cl_𝒫(U) = 𝒞_*(U) = [−1, 1]ᵈ ∩ ℤᵈ`, whose
only vertex off `∂cl_𝒫(U)` is `0`. Since `U` has no edge, the pairing is `0` for every `w`, while the indicator `u` of
`{0}` has `−∇·a∇u(0) = 2d`, so `u ∉ A_*(U)`.

**Correction.** The boundary symbol is missing before `cl_𝒫(U)`: line 1732 reads "where `𝒞_0(U)` denotes the set of
functions `w : 𝒞_*(U) → ℝ` equal to `0` on `𝒞_*(U) ∩ ∂cl_𝒫(U)`", with the lattice boundary `∂` of AD18.tex:273. These
are the test functions of the equation of line 1723, which is required off `∂cl_𝒫(U)`, and this is the space that
Lemma 4.3 uses (AD18.tex:1853–1859): the maximizer of `ν(U, p)` is affine on `𝒞_*(U) ∩ ∂cl_𝒫(U)` (where `𝒞_*(U)` is
one component, erratum E3 (c)), and `ν(U, p)` is the infimum over `w ∈ 𝒞_0(cl_𝒫(U))` of
`(2|cl_𝒫(U)|)⁻¹ ⟨p + ∇w, a(p + ∇w)⟩_{𝒞_*(U)}`. The pairing at line 1730 is `⟨∇w, a∇u⟩_{𝒞_*(U)}`. With the factor `1/2`
of erratum E2, summation by parts gives `⟨∇w, a∇u⟩_{𝒞_*(U)} = Σ_{x ∈ 𝒞_*(U)} w(x) (−∇·a∇u)(x)`, and the indicators of
the points of `𝒞_*(U) ∖ ∂cl_𝒫(U)` as test functions give the equivalence (`e.Avarchar`).

**In the library.** `Rigidity.Conductance.sourceHarmonic` follows the operator definition of line 1723: the functions
on `sourceClusterVertices` at which the weighted operator `envOperatorAt` vanishes at every point outside
`latticeBoundary (sourcePartitionClosure (openEdges a) U)` (`Proofs/Conductance/SourcePartitionNu.lean:27–31`), with
`latticeBoundary` the boundary `∂` of AD18.tex:273. The test space of line 1732 and the pairing of line 1730 do not
enter its definition.
