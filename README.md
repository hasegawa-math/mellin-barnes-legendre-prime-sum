# A Mellin–Barnes formula for the prime sum of log P_n((q²+1)/(q²−1))

Error bounds and polylogarithmic operation count.

Tetsu Hasegawa, 2026-12-25

Archived on Zenodo: https://doi.org/10.5281/zenodo.25631609

## Statement

Let P_n be the Legendre polynomial and F(t) = log P_n((t²+1)/(t²−1)).
For 1 < c < 2,

    Σ_{q prime} F(q) = (1/2π) ∫_{−∞}^{∞} F̃_χ(c+iτ) P(c+iτ) dτ,

where F̃_χ is the Mellin transform of χ·F (χ a smooth cutoff) and
P(s) = Σ_q q^(−s) = Σ_{m≥1} μ(m)/m · log ζ(ms).

The note gives a proof that the sum can be computed to accuracy ε in
O(polylog(n/ε)) arithmetic operations. The Riemann hypothesis is not used.

![main formula](mellin-barnes-main-formula.png)

## Files

| File | Content |
|---|---|
| `mellin-barnes-revised.pdf` | The note (4 pages) |
| `mellin-barnes-revised.tex` | LaTeX source of the note |
| `mellin-barnes-main-formula.png`, `.tex` | The main formula on one page |
| `MellinBarnesElem.lean` | Lean 4 formalization of eleven elementary inequalities used in the proofs |

## Ingredients of the proof

- A product representation of F.
- A truncated periodic trapezoidal rule for Laplace's integral: error at most 3e^(−L) with O(L^(3/2)) nodes.
- A decay bound for the Mellin transform.
- Poisson summation.

Classical results cited without proof: Laplace's integral, Bruns' inequality,
Poisson summation, the trapezoidal rule in a strip, Euler–Maclaurin summation for ζ.

## Lean file

`MellinBarnesElem.lean` (namespace `MellinBarnes`) contains:
`cosh_eta`, `factor_identity`, `geom_tail`, `abs_log_one_add_le`, `gevrey_choice`,
`far_coeff_bound`, `laplace_factor`, `peak_bound`, `bernoulli_half`, `mgf_bound`,
`chernoff_exponent`.

- No `sorry`. Axioms used: `propext`, `Classical.choice`, `Quot.sound`.
- Built with Lean 4.36.0 and Mathlib inside a larger Lake project.
- The file is not a standalone project: it has no `lakefile`. To build it,
  place it in a Lake project that depends on Mathlib.
- The Lean file covers elementary inequalities only. The main theorem itself is not formalized.

## Status

- The proofs were written with AI assistance and have not been checked by an independent reader.
- The trapezoidal rule was compared numerically with a 30-digit recurrence for n up to 3×10⁶.
- No novelty is claimed for the classical components.
