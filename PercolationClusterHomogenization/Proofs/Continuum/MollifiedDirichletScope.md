# Mollified Dirichlet estimates

The estimates use the common geometric–Meyers scale, a partition-resolved cube,
the mollified boundary datum, and a weak homogenized harmonic solution with its
trace. The quantity controlled on the right is the discrete gradient norm
`cubeGradNorm` at exponent `p`.

The geometric–Meyers scale is not compared here with the original Meyers
threshold used in the paper. The interior estimate assumes `1 ≤ l < m`; no
specialization to `l = ceil(7m/8)` is asserted without its scale conditions.
The proof converts the outer lattice-cardinality normalization to the
Lebesgue average on each physical cube. The open and closed inner cubes give
the same restricted Lebesgue measure.
