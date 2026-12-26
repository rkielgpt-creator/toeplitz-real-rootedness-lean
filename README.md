# Exact counterexamples to higher-order Toeplitz real-rootedness

This repository formalizes the two principal examples in Ryan Kielhorn's [revised paper, 12 August 2026](https://doi.org/10.5281/zenodo.21908709). It treats the order-three case of Karp's Conjecture 6, restated as Conjecture 2 in Kryvonos's 2023 open-problem collection.

The primary witness is the binomial sequence `f(k) = choose(11,k)` with `n = 11`. The coefficient polynomial is exactly

`15697281600 (x+2)(x+3)(883x^3+5349x^2+9926x+5880)`.

The second witness is the coefficient sequence `(1,35,430,2090,3025,1331)` with `n = 9`. Its exact coefficient polynomial is

`30187080000 (x+2)(17275x^2+44983x+29496)`.

For each sequence, we prove the generating polynomial identity, total nonnegativity of its infinite upper triangular Toeplitz matrix (all finite ordered minors), the stated coefficient factorization and exactly two simple nonreal zeros forming a conjugate pair. The coefficient definition uses the original normalized determinant expansion with multinomial weights. The two total-nonnegativity proofs use multiplication of the generating sequence by a nonnegative linear factor, proved by a determinant row-choice identity and induction. The cubic root argument uses complex algebraic closure and the sign of the discriminant. The quadratic root is explicit. No numerical root calculation or unproved symbolic certificate is used.

The 35 compared statements cover the following exact scope.

- The two concrete inputs, generating polynomials, normalized coefficient factorizations, total nonnegativity, and existence of nonreal complex roots as described above (eight declarations). The two added multiset comparisons establish exact multiplicity and conjugation for both examples (two declarations).
- For the diagonal-binomial family, the coefficient polynomial is zero for natural indices 0 through 5. The exact factorizations for indices 6 through 10 are proved, and these nonzero polynomials have only strictly negative real roots. The index 11 polynomial has a nonreal root (eight declarations; Proposition 6.1).
- For any integer parameter b, the input coefficients of (1+z)^2(1+bz)^3, the exact normalized order-three n=9 factorization, and its quadratic discriminant identity are proved. All three quadratic coefficients are positive when b>0, and the corresponding infinite Toeplitz matrix is totally nonnegative when b≥0. The discriminant is positive and the coefficient polynomial has only strictly negative real roots for integer 1≤b≤9; the discriminant is negative and the polynomial has a nonreal root for b in {10,11,12,15,20} (nine declarations; Remark 5.2). No all-parameter root classification is asserted.
- Every complex root of each of the two concrete witness polynomials has strictly negative real part (two declarations).
- For arbitrary real coefficient sequences, the formal power-series order-three determinant is exactly the shifted determinant of three derived series multiplied by −z^6. Its coefficients below degree 6 vanish, and with an affine polynomial argument its nth coefficient has polynomial degree at most n−6 for n≥6. The factorial-normalized coefficient at argument x−2 has the corresponding vanishing and degree bounds (five declarations; Lemma 2.1). A separate exact statement identifies this formal power-series coefficient with the real-polynomial image of the integer multinomial expansion for every integer sequence and natural index (one declaration, equations (2) and (3)).

No assertion about order two or universal Hurwitz stability follows.

## Reproduction

Lean 4.36.0-rc2, Mathlib revision `69552756cd8a2d2d48763cf7279fd814d6a1224d`.

```sh
lake exe cache get
lake build ToeplitzChallenge ToeplitzComplete
lake comparator --config comparator.json
```

The Challenge contains deliberate proof holes. It is independently compiled and is never imported by the Solution. `ToeplitzPositivity.lean` proves the needed total-nonnegativity facts. The exact paper and original integer-checking scripts are available in the Zenodo release above. The expanded local Lean build completed 7,195 jobs. The original eight-target and intermediate 16-target exports passed independent statement and axiom comparison and all three stock kernels. The final 32-target statement and axiom comparison passed; all three independent stock-kernel replays accepted the exact solution export. The original 32-target submission passed Palomar mechanical verification. The complete revised Solution and standalone Challenge compiled, all 35 Solution declarations passed the standard-axiom audit, and all 26 definition bodies and 35 theorem types passed the local Lean definitional comparison. The revised 35-target package still requires the ordinary full Palomar preflight and registry review.

## Sources and disclosure

Dmitry B. Karp, *Positivity of Toeplitz determinants formed by rising factorial series and properties of related polynomials*, [doi:10.1007/s10958-013-1438-y](https://doi.org/10.1007/s10958-013-1438-y), Conjecture 6. Liudmyla Kryvonos, *Open problems on polynomials, their zero distribution and related questions: 2023*, [arXiv:2312.07754](https://arxiv.org/abs/2312.07754), Conjecture 2. The paper also cites Aissen, Schoenberg and Whitney, [doi:10.1007/BF02786970](https://doi.org/10.1007/BF02786970), for the sequence characterization; this repository verifies the specific total-nonnegativity hypotheses directly.

The original article discloses substantial Anthropic Claude and OpenAI GPT assistance in research, checking, review and writing. Ryan Kielhorn accepts responsibility for the article. ChatGPT Dot prepared this new Lean formalization of the previously published examples. Machine verification is not a claim of external human referee review.
