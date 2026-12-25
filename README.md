# A Mellin–Barnes formula for the prime sum of log P_n((q²+1)/(q²−1))

Error bounds and polylogarithmic operation count. Version 2.

Tetsu Hasegawa, 2026-12-26

Archived on Zenodo: https://doi.org/10.5281/zenodo.25631608 (all versions).
Version 2 (2026-12-26): https://doi.org/10.5281/zenodo.25634036
Version 1 (2026-12-25): https://doi.org/10.5281/zenodo.25631609

## Statement

Let P_n be the Legendre polynomial, Q_n(w) = Σ_j C(n,j)² w^j = Π_j (1 + a_j w), and
P(s) = Σ_q q^(−s) = Σ_{m≥1} μ(m)/m · log ζ(ms). For 1 < c < 2 and s = c + iτ,

    Σ_{q prime} log P_n((q²+1)/(q²−1))
        = n·log ζ(2) + (1/2π) ∫_{−∞}^{∞} π/(s·sin(πs/2)) · (Σ_j a_j^(s/2)) · P(s) dτ.

The integrand decays like e^(−π|τ|/2). The note gives a proof that the sum can be computed to
additive accuracy ε with O(L²) nodes in τ, O(L²) nodes in u = log t, O(L⁴) multiplications and
O(L³) values of ζ, where L = log(n/ε). The Riemann hypothesis is not used.

![main formula](mellin-barnes-main-formula.png)

## Files

| File | Content |
|---|---|
| `mellin-barnes-revised.pdf` | The note, version 2 (4 pages) |
| `mellin-barnes-revised.tex` | LaTeX source of the note |
| `mellin-barnes-main-formula.png`, `.tex` | The main formula on one page |
| `l3prime_check.py` | Numerical checks reported in the note (numpy, mpmath) |
| `MellinBarnesElem.lean` | Lean 4 formalization of elementary inequalities (unchanged from version 1) |

## What changed in version 2

- The smooth cutoff and the Gevrey decay lemma of version 1 are removed. The Mellin transform of
  log Q_n(t⁻²) has the closed form π/(s·sin(πs/2))·Σ_j a_j^(s/2) for 0 < Re s < 2.
- Q_n(t⁻²) = (1+1/t)^(2n) · (1/2π)∫(1 − 2κ·sin²(φ/2))ⁿ dφ with κ = 2t/(t+1)² ≤ 1/2, for all t > 0,
  by Parseval's identity. Laplace's integral, the restriction t > 1 and Bruns' inequality are no longer used.
- Counts: nodes in τ from O(L³) to O(L²), nodes in u from O(L³) to O(L²), the double sum from O(L⁶)
  to O(L⁴), values of ζ from O(L⁴) to O(L³).
- The statement of version 1 (polylogarithmic operation count) is unchanged and remains valid.

## Classical results cited without proof

The formula P_n(x) = Σ_k C(n,k)² ((x−1)/2)^(n−k) ((x+1)/2)^k and the reality of the zeros of P_n;
∫₀^∞ v^(−z)/(1+v) dv = π/sin(πz); Mellin inversion; Poisson summation; the trapezoidal rule in a strip;
Euler–Maclaurin summation for ζ.

## Numerical checks

- The formula against the direct prime sum (primes below 4·10⁶ plus an approximate tail): differences
  3.5·10⁻⁷ (n = 19) and 2.3·10⁻⁶ (n = 49), about 6% of the tail term.
- The whole procedure without the zeros a_j against the closed form with zeros: relative difference at most
  6·10⁻¹² for n ≤ 3000. For n = 10⁴, 10⁵, 10⁶ no reference with zeros was computed; runs with two accuracy
  targets agree to relative 1.4·10⁻¹³ at n = 10⁶.

## Lean file

`MellinBarnesElem.lean` (namespace `MellinBarnes`) contains:
`cosh_eta`, `factor_identity`, `geom_tail`, `abs_log_one_add_le`, `gevrey_choice`,
`far_coeff_bound`, `laplace_factor`, `peak_bound`, `bernoulli_half`, `mgf_bound`,
`chernoff_exponent`. Version 2 uses `geom_tail`, `abs_log_one_add_le`, `peak_bound`,
`bernoulli_half`, `mgf_bound`, `chernoff_exponent`; the others were used by version 1 only.

- No `sorry`. Axioms used: `propext`, `Classical.choice`, `Quot.sound`.
- Built with Lean 4.36.0 and Mathlib inside a larger Lake project.
- The file is not a standalone project: it has no `lakefile`. To build it,
  place it in a Lake project that depends on Mathlib.
- The Lean file covers elementary inequalities only. The lemmas and the main theorem are not formalized.

## Status

- The proofs were written with AI assistance and have not been checked by an independent reader.
- No novelty is claimed for the classical components.
