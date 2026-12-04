# OeisA385912

Lean 4 formalization establishing the exact closed form, all-order subdiagonal rationality, and complete resolutions of the parity and modulo-$3$ conjectures for [OEIS A385912](https://oeis.org/A385912) and its parent triangle [OEIS A385910](https://oeis.org/A385910) (Paul D. Hanna, July 14, 2025), accompanied by an AMS LaTeX paper in [`paper/oeis_a385912.pdf`](paper/oeis_a385912.pdf).

## Main Results

Let $A(x, y) = \sum_{n \ge 1} \sum_{k=0}^{n-1} T(n, k) x^n y^k \in \mathbb{Z}[y][[x]]$ be the formal power series normalized by $A(x, y) = x + O(x^2)$ and satisfying $A(x, y)\,A(x^2 + 2xy A(x, y)^2, y) = A(x^3 + 3xy A(x, y)^3, y)$ (OEIS A385910), and let $a(n) = -T(n + 2, n)$ ($n \ge 1$) be its unsigned first subdiagonal (OEIS A385912). All definitions and theorems live in `OeisA385912.lean` (`namespace OeisA385912`):

- **Well-posedness and boundary structure of A385910** (`isOeisA385910Series_oeisA385910Series`, `existsUnique_isOeisA385910Series`, `oeisA385910_eq_zero_of_le`, `oeisA385910_col_zero`, `oeisA385911Series_functional_eq`, `oeisA385910_col_one`, `sum_oeisA385910_eq_catalan`): unique existence and triangular support of $A(x, y)$, column $0$, the functional equation and $3$-smooth formula $T(2^b 3^c + 1, 1) = (-1)^b \binom{b+c}{b}$ for column $1$ ([OEIS A385911](https://oeis.org/A385911)), and Catalan row sums $\sum_{k=0}^{n-1} T(n, k) = C_{n-1}$ ([OEIS A000108](https://oeis.org/A000108)).
- **Closed form, recurrence, growth, and subdiagonal hierarchy** (`oeisA385910DiagSeries_zero_eq`, `oeisA385910_main_diag`, `oeisA385910DiagSeries_one_eq`, `oeisA385912_closed_forms`, `oeisA385912_eq_neg_subdiag`, `oeisA385912Series_eq_neg_diagOne`, `oeisA385912_initial_values`, `oeisA385912_recurrence`, `oeisA385912_pos_and_ratio_bounds`, `tendsto_oeisA385912_ratio`, `oeisA385910DiagSeries_two_param`, `oeisA385910_second_subdiag`, `oeisA385910DiagSeries_rational_param`): $D_0 = 1 + t D_0^3$ ([OEIS A001764](https://oeis.org/A001764)), $-D_1 = t D_0 (1 + 2t D_0^2)^2 / (1 - 3t D_0^2)$, $a(1) = 1$ and $a(n) = \frac{25n - 26}{3(3n - 2)}\binom{3n - 2}{n - 1}$ for all $n \ge 2$, first-order polynomial recurrence, $a(n) \ge 1$, $6 a(n) < a(n + 1) < \frac{27}{4} a(n)$ ($n \ge 2$), $a(n + 1)/a(n) \to 27/4$, explicit second-subdiagonal parameterization and binomial-sum formula, and all-order subdiagonal rationality with pole order at most $2m - 1$ at $u = 1/2$.
- **Kummer valuation law, Conjecture (C.1), and modulo-$4$ structure** (`oeisA385912_padicValNat_law`, `oeisA385912_two_adic_laws`, `oeisA385912_mod_four_eq_choose`, `isFibbinary_tfae`, `oeisA385912_odd_iff`, `oeisA385912_odd_iff_fibbinarySeq`, `oeisA385912_odd_or_four_dvd`, `oeisA385912_fibbinary_mod_four`, `oeisA385912_pos_and_odd_iff`): universal $p$-adic valuation law for $v_p(a(n))$, proof that $a(n)$ is odd iff $n = 2m + 1$ with $m$ Fibbinary ([OEIS A003714](https://oeis.org/A003714)), exclusion of $2 \pmod 4$, and $a(2m + 1) \equiv (-1)^{\iota(m)} \pmod 4$ for every Fibbinary $m$.
- **Conjectures (C.2)--(C.3) and congruences modulo $9$, $72$, and $12$** (`oeisA385912_mod_three_classification`, `oeisA385912_mod_three_sumTwoDistinctPow3Seq`, `oeisA385910_signed_subdiag_mod_three`, `not_oeisA385912_literal_unsigned_mod_three`, `oeisA385912_mod_nine_classification`, `oeisA385912_pow_three_succ_mod_72`, `oeisA385912_mod_twelve_image`): verbatim confirmation of (C.2)--(C.3) for the signed subdiagonal $T(n + 2, n) = -a(n)$ and swapped-$\{1, 2\}$ classification for unsigned $a(n)$ ([OEIS A038464](https://oeis.org/A038464)), four-stratum modulo-$9$ classification into $\{1, 4, 7, 8\}$, sharp supercongruence $a(3^k + 1) \equiv 8 \pmod{72}$ with $\gcd(a(4) - 8, a(10) - 8) = 72$, and exact attained residue set $\{a(n) \bmod 12 : n \ge 1\} = \{0, 1, 3, 4, 7, 8, 9\}$.

## Repository Layout

- `OeisA385912.lean` -- complete formalization (`leanprover/lean4:v4.35.0-rc2` with Mathlib).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement-only challenge module, solution entry point, and `comparator` configuration for all thirty-six exported theorems.
- `formalization.yaml` -- project metadata and alignment between `paper/oeis_a385912.tex` and `OeisA385912.lean`.
- `paper/oeis_a385912.tex`, `paper/oeis_a385912.pdf` -- companion mathematical paper.

## Verification

```sh
lake exe cache get
lake build
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `decide`, `native_decide`, or `maxHeartbeats` overrides.

## License

Apache-2.0 (see `LICENSE`).
