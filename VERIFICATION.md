# Local verification

The exact three files in the cited Zenodo release were checked against their record MD5 checksums. The paper PDF SHA-256 is `9bea83f5bb91e376c632bd1dafea3f449e71d27a9e271fffb0d3598ce7e2d76f`.

- Lean 4.36.0-rc2 and Mathlib 69552756cd8a2d2d48763cf7279fd814d6a1224d.
- Lake build: 7,183 successful jobs.
- Challenge source SHA-256: `92ae9eed4b98352c5ba7261f22c72baf47ce2e11d928a2e949bbc163a12267e8`. The isolated Challenge was built from identical bytes with canonical Mathlib imports only.
- Challenge export SHA-256: `415c14eb4fd1993499f7f8128817716e6d64e8239634428b0d8dfbdb3747218e`.
- Solution export SHA-256: `f37f10071d357897e96b0071fd301404164d7ca4ba7c46443cb4778832daa204`.
- The comparator's supported export mode reached the kernel replay phase, after comparison of statements and axiom closures. The local isolated subprocess launcher could not create its required network namespace. No isolation bypass was used.
- The same exact solution export independently passed each stock kernel executable: Lean (exit 0), NanoDa (exit 0) and con-ron verified (exit 0, 47,660 declarations).

These are local preparation checks, not the official Palomar registration verdict. The standard Palomar process remains required.

## Expanded completeness audit

The final 32-target build completed 7,195 jobs. It includes real-coefficient power-series determinant reduction and exact normalized coefficient vanishing/degree bound, the parametric family and its exact discriminants and root classifications, the diagonal family and both Hurwitz-stability statements. Independent challenge/solution type and axiom comparison reached kernel launch. A first attempt exposed a generated matcher-name difference between separately elaborated recursive definitions; both are now explicitly defined using Nat.rec, with unchanged mathematical recursion. Final three stock kernel checks all exited 0, and con-ron accepted 48,024 declarations in verified mode. The intermediate 16-target checked exports passed all three stock kernels (con-ron verified 47,687 declarations). The local whole-project audit of seven non-Challenge modules found 168 safe declarations reaching only standard axioms. The final explicit recursion whole-project audit covered 166 safe declarations in seven modules, standard axioms only. Three unsafe or partial compiler helper declarations were separately excluded. The original 32-target version was subsequently submitted; it passed Palomar mechanical verification.

Final expanded exports: Challenge SHA-256 `25101690e3144fcca69825878f94d56e457caccc3d242c835019a73173ee4e87`; Solution SHA-256 `d024a1d2e0882f8314c02a7bea248a9ad4ac338cb1617222fc5007bf41713eab`. The comparator process itself could not start its isolated kernel subprocess because the local network namespace is not available; the exact exports were subsequently accepted by all three stock independent kernels separately. No relaxation of the registry procedure is requested.

## Exact fidelity revision

The updated comparator lists 35 declarations. The three added theorem bodies, with identical definitions and exact original dependencies needed for their proofs, passed a targeted local Lean kernel and separate standard-axiom audit. The targeted module used a smaller import closure; the full release retains the original complete import graph. The exact 35-target comparison requires independent full mechanical preflight. No review or registration decision is asserted for this revision.

### Revised 35-target local verification

The exact revised Solution and standalone Challenge both compiled in the
pinned Lean toolchain. The complete original proof import graph was retained;
the previously checked original Positivity, Solution and Reduction dependencies
were reused byte-for-byte, and the exact Diagonal, Family, Hurwitz and revised
Complete modules were then built in sequence. The Solution emits a few
ordinary unused-tactic or unused-simp-argument linter warnings, but no proof
errors. The standalone Challenge emits its 35 intentional proof-hole warnings.
An independent axiom audit of all 35 exact Solution declarations found only
propext, Classical.choice and Quot.sound.

A local namespace-separated definitional-type comparison first matched 32
of the 35 statements directly, but could not align three symbolic recursive
expressions across the two separately named environments. The follow-up
comparison checks every involved definition's type and actual definition body
in dependency order, aligns only definitions that have already passed the
definitional check, and then compares the theorem types. All 26 definition
comparisons and all 35 theorem comparisons passed. No theorem statement,
definition or proof body was changed to obtain this comparison. The exact
local check sources, logs and checked source hashes are retained in
audit/Final35*.

These are precise local verification checks, not an official Palomar
comparator or external-kernel run for the revised package. The ordinary full
Palomar workflow remains required, and no editorial decision is claimed.
