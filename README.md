# The Alon-Tarsi conjecture at orders 2p

Nils Juenemann. Preprint, December 2026.

The Alon-Tarsi conjecture says that for every even n the numbers of even and odd Latin squares of order n differ;
equivalently, the coefficient D_n of x_11 x_12 ... x_nn in det(X)^n is nonzero. The paper proves

    D_2p ≡ 5 p^6 W_p (mod p^7),   W_p = (C(2p, p) - 2)/p^3,

for every prime p ≥ 5. Hence the conjecture holds at n = 2p for every prime p ≥ 7 that is not a Wolstenholme prime
(a prime dividing W_p). The only known Wolstenholme primes are 16843 and 2124679, and there are no others below 10^11
(Booker, Hathi, Mossinghoff and Trudgian). This settles the previously open orders 122, 302 and 326, so that the
conjecture holds for all even n ≤ 122. With a recent preprint of Bachmann (infinitely many primes are not Wolstenholme
primes), it holds at infinitely many orders.

The proof writes D_2p as a trace built from an integral boundary operator and its Hodge conjugate. Modulo p^3 the trace
of a word in these two operators depends only on its length. Pure traces are evaluated through circuit partitions and
Bernoulli congruences; a congruence on circulant matrices and an orbit count extend the evaluation to mixed words.

| File | Content |
|---|---|
| `paper/` | LaTeX sources |
| `The-Alon-Tarsi-conjecture-at-orders-2p.pdf` | the preprint |
| `lean/` | Lean 4 formalisation (Lean 4.34.0, Mathlib v4.34.0), library `AlonTarsiTwoP`; `lean/README.md` lists the formalised statements |
| `tex/` | build rules and style file of the paper |

Formalisation: all proofs of the paper are checked by the Lean kernel. This covers Theorem 1.1, the orders 122, 302
and 326 of Corollary 1.2, and Corollary 6.1. There is no `sorry` and no `native_decide`, and every formalised statement
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The range p < 10^11 in Corollary 1.2 rests on
the cited computation of Booker, Hathi, Mossinghoff and Trudgian. The version cited in the preprint is tag
`alon-tarsi-2p-v1` of https://github.com/totallyunknown/alon-tarsi-2p.

## Building

```
make -C paper                    # the PDF (needs tectonic)
cd lean && lake exe cache get && lake build && lake env lean Verify.lean
```

`Verify.lean` prints the formalised statements and their axioms.

## Licence

The Lean sources are released under the Apache License 2.0 (`lean/LICENSE`). The modules that are copied from earlier
libraries of the author are listed in `lean/README.md`.
