# Exact counterexamples to higher-order Toeplitz real-rootedness

This repository formalizes the two principal examples in Ryan Kielhorn's [revised paper, 12 August 2026](https://doi.org/10.5281/zenodo.21908709). It treats the order-three case of Karp's Conjecture 6, restated as Conjecture 2 in Kryvonos's 2023 open-problem collection.

The primary witness is the binomial sequence `f(k) = choose(11,k)` with `n = 11`. The coefficient polynomial is exactly

`15697281600 (x+2)(x+3)(883x^3+5349x^2+9926x+5880)`.

The second witness is the coefficient sequence `(1,35,430,2090,3025,1331)` with `n = 9`. Its exact coefficient polynomial is

`30187080000 (x+2)(17275x^2+44983x+29496)`.

For each sequence, we prove the generating polynomial identity, total nonnegativity of its infinite upper triangular Toeplitz matrix (all finite ordered minors), the stated coefficient factorization and the existence of a nonreal zero. The coefficient definition uses the original normalized determinant expansion with multinomial weights. The two total-nonnegativity proofs use multiplication of the generating sequence by a nonnegative linear factor, proved by a determinant row-choice identity and induction. The cubic root argument uses complex algebraic closure and the sign of the discriminant. The quadratic root is explicit. No numerical root calculation or unproved symbolic certificate is used.

The original eight statements formalize the published counterexamples. The expanded comparison includes Proposition 6.1: the diagonal-binomial members below six vanish, those from six through ten are nonzero and have strictly negative real zeros only, and eleven is the first failure in this family. The expanded proof also includes the arbitrary finite-sequence order-three degree reduction and exact normalization (Lemma 2.1), the parametric family identity and discriminant formulas, positivity and real-rootedness outcomes in Remark 5.2, and the Hurwitz-stability of both displayed examples. No assertion about order two follows.

## Reproduction

Lean 4.36.0-rc2, Mathlib revision `69552756cd8a2d2d48763cf7279fd814d6a1224d`.

```sh
lake exe cache get
lake build ToeplitzChallenge ToeplitzComplete
lake comparator --config comparator.json
```

The Challenge contains deliberate proof holes. It is independently compiled and is never imported by the Solution. `ToeplitzPositivity.lean` proves the needed total-nonnegativity facts. The exact paper and original integer-checking scripts are available in the Zenodo release above. The expanded local Lean build completed 7,195 jobs. The original eight-target and intermediate 16-target exports passed independent statement and axiom comparison and all three stock kernels. The final 32-target statement and axiom comparison passed; all three independent stock-kernel replays accepted the exact solution export. The registry performs its own verification before registration.

## Sources and disclosure

Dmitry B. Karp, *Positivity of Toeplitz determinants formed by rising factorial series and properties of related polynomials*, [doi:10.1007/s10958-013-1438-y](https://doi.org/10.1007/s10958-013-1438-y), Conjecture 6. Liudmyla Kryvonos, *Open problems on polynomials, their zero distribution and related questions: 2023*, [arXiv:2312.07754](https://arxiv.org/abs/2312.07754), Conjecture 2. The paper also cites Aissen, Schoenberg and Whitney, [doi:10.1007/BF02786970](https://doi.org/10.1007/BF02786970), for the sequence characterization; this repository verifies the specific total-nonnegativity hypotheses directly.

The original article discloses substantial Anthropic Claude and OpenAI GPT assistance in research, checking, review and writing. Ryan Kielhorn accepts responsibility for the article. ChatGPT Dot prepared this new Lean formalization of the previously published examples. Machine verification is not a claim of external human referee review.
