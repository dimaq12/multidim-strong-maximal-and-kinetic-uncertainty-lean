# Lower bounds for the strong maximal operator on weighted spaces in all dimensions, and explicit constants in the kinetic transfer of regularity

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/multidim_strong_maximal_and_kinetic_uncertainty.pdf` by Dmitry Serikov. The two parts are independent.

## Part I. The strong maximal operator

A. K. Lerner (arXiv:2609.14008) constructed weights on `ℝ²` with arbitrarily large rectangular `A₂` characteristic for
which the norm of the strong maximal operator on `L²(w)` is at least `c [w] √(log [w])`. His construction is extended here to
all dimensions `n ≥ 2` and all `1 < p < ∞`.

* `strong_maximal_lower_bound`: there are `c, C > 0` and `A₀ > 1` such that for every `A ≥ A₀` there is a weight `w` on `ℝⁿ`
  with `A ≤ [w] ≤ C A` and `‖M_s‖ ≥ c [w]^(1/(p-1)) (log [w])^((n-1)/p)` on `L^p(w)`.
* `no_smaller_power`: for `s < (n-1)/p` there is no bound `K [w]^(1/(p-1)) (1 + log [w])^s`.

The operator and the characteristic are defined with all axis-parallel closed boxes in `ℝⁿ` and Lebesgue measure.
The optimal order is not known: the best known upper bound, due to S. Ombrosi and G. Rey (arXiv:2609.17246), has the larger
power `n/(p-1) - ⌊n/2⌋/(2p(p-1))`.

## Part II. Transfer of regularity

P. Auscher (arXiv:2611.30703) proved that `‖|D_x|^(αβ/(α+β)) f‖ ≤ C (‖|D_v|^β f‖ + ‖|T|^α f‖)` in `L²(ℝ × ℝ^d × ℝ^d)` for all
`α, β > 0`, where `T = ∂_t + v·∇_x`, by reduction to an uncertainty inequality on the line (a special case of Cowling and Price, 1984). That paper contains a proof of the latter by
compactness, and one by the entropy inequality of Hirschman, Beckner and Białynicki-Birula–Mycielski, which gives an explicit constant. Here:

* `uncertainty_additive`: explicit constants (not sharp) for the inequality on the line for all `α, β > 0` and all `u ∈ L²(ℝ)`,
  obtained from the classical localisation argument of Faris and Price.
* `kinetic_transfer`: the kinetic inequality with the constants `2 (8/π)^(β/2)` and `2 (8/π)^(α/2)`.
* `heisenberg`, `heisenberg_gauss`: the inequality of Heisenberg, Pauli and Weyl for all `u ∈ L²(ℝ)` (proved by translations without smoothing), with equality for the Gaussian.
* `kinetic_transfer_one`: `‖|D_x|^(1/2) f‖² ≤ ‖∇_v f‖² + ‖T f‖²`. The constant one is optimal.

`ℝ^d` may be any finite-dimensional Euclidean space. The three energies (`xEnergy`, `vEnergy`, `transportEnergy`) are defined through the Fourier transform on `L²`, with the partial Fourier transform constructed in `PartialFourier`; the differential operators `∇_v` and `T` do not occur directly in the formal statements. A companion repository (<https://github.com/dimaq12/local-matrix-maximal-and-kinetic-transfer-lean>) treats the transfer of regularity in `L^p` (`1 ≤ p ≤ ∞`) for Nikolskii difference quotients along the free transport.

## Scope and related formalisations

The theorems assume no result from the literature. The following are proved or noted in the paper only:

* the optimality of the constant one in the kinetic inequality (the optimality on the line is formalised);
* the remarks (including the constants from the entropy inequality, the scale-invariant multiplicative form `‖|D_x|^(1/2) f‖² ≤ 2 ‖∇_v f‖ ‖T f‖`, and the commutator argument) and the comparisons with Lerner (arXiv:2609.14008) and Ombrosi–Rey (arXiv:2609.17246);
* the identification of `transportEnergy` and `vEnergy` with the differential operators `T = ∂_t + v·∇_x` and `∇_v`, the equivalence of closed and open boxes in `M_s`, the measurability of `M_s f`, the equality of the operator norm on real and complex functions, and the existence of a box meeting both `{w = 0}` and `{w > 0}` in positive measure.

Upper bounds for the strong maximal operator and the finiteness of its norm, the entropy inequality, and optimal constants for `(α, β) ≠ (1, 1)` are not treated.

Related Lean 4 developments exist in Formal Papers (<https://github.com/google-deepmind/formal-papers>, revision `bad0998`: `StrongMaximal/DyadicGrid.lean` with `MeasureTheory.strongMaximal`, open-box equivalence and measurability; `StrongMaximal/StrongWeight.lean` and accompanying modules with the rectangular `A_p` characteristic and the Ombrosi–Rey upper bounds; `Fourier/Uncertainty/HeisenbergL2.lean` with the directional Heisenberg–Pauli–Weyl inequality on `L²` and Gaussian equality proved by smoothing; `Uncertainty/HigherOrderInequalities.lean`; and `KineticTransport/GalileanGroup.lean`). Lerner's lower bound and its multi-dimensional extension, the additive uncertainty inequality on the line for all `α, β > 0`, the partial Fourier transform on `L²`, and the kinetic uncertainty inequalities are not there. Tau Ceti (<https://github.com/TauCetiProject/TauCeti>, revision `a6aa3845`) has no overlap with the results formalised here. Neither library is used as a dependency.

## Modules

| Module | Content |
|---|---|
| `MassRecurrence` | the recurrence for the masses, the growth bound, the hyperbolic region |
| `LatticeCount` | the number of lattice points |
| `IntervalPartition` | the geometric partition, reflection, comparison of intervals |
| `StrongMaximal` | the strong maximal operator, the rectangular characteristic, the operator norm |
| `ExtremalWeight` | the weights, their characteristic, the testing argument |
| `LowerBound` | the lower bound and its corollary |
| `FourierL2` | the Fourier transform on `L²` as a function, changes of variables |
| `Uncertainty` | uncertainty inequalities on the line |
| `PartialFourier` | the partial Fourier transform |
| `Kinetic` | the free flow and the kinetic inequalities |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper (159 in each).

`python3 scripts/verify_strong_maximal_and_kinetic_uncertainty.py` (requires `numpy`) tests the lemmas and constants of the paper
by exact and floating-point computations and writes `scripts/strong_maximal_and_kinetic_uncertainty_verification.json`.

## License

Apache-2.0.
