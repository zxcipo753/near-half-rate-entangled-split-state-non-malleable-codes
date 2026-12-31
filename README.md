# Near-Half-Rate Classical Split-State Non-Malleable Codes Against Arbitrary Entangled Quantum Tampering

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu**  
December 31, 2026 · v2.0.0

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25820357)

Each code stores $\ell=n-\lfloor n/A\rfloor$ bits in two classical $n$-bit shares and decodes correctly for every coin tape. The two laboratories may share randomness and use arbitrary local workspace. They cannot communicate. For each strategy one message-independent law simulates the decoded classical output for every prescribed payload, including rejection and a symbol that copies the payload. The result does not simulate the residual laboratories.

## Results

Write $L=\lceil\log_2 n\rceil$ and $Z=\lceil\log_2(L+1)\rceil$. The rate is at least $1/2-1/(2A)$.

| Construction | Parameters | Initial shared state | Error bound for sufficiently large $n$ |
| --- | --- | --- | --- |
| Theorem 1 | One polynomial-time family for every integer $8\le A\le L$ | Arbitrary tensor-product density operator | $2^{-\Omega(n/[L(A+Z)^{2C}])}$ with absolute constants |
| Theorem 2 | Fixed integer $A\ge8$ | Schmidt number at most $2^{c_A n}$ | $2^{-e_A n}$ for constants $c_A,e_A>0$ |

Setting $A=L$ in Theorem 1 gives rate at least $1/2-1/(2L)$ and exponent $\Omega(n/L^{1+2C})$. For any fixed $0<\xi<1/2$, take a fixed integer $A\ge\max(8,1/(2\xi))$. Both rates are then at least $1/2-\xi$. Under arbitrary entanglement the exponent is $\Omega_A(n/[L(1+Z)^{2C}])$. The linear exponent in Theorem 2 covers $\lfloor c_A n\rfloor$ shared Bell pairs. Shared coins may select admissible branches. Correlated classical flags must be included in the resource or the bound imposed branchwise.

**A linear exponent at fixed rate loss under unrestricted entanglement remains open.** The directed rank obstruction (B8) concerns a class of matrix certificates. It gives no lower bound on the error of the codes.

## Changes in v2.0.0

The fixed-loss construction in v1.0.0 already attained the limiting rate with stretched-exponential error $2^{-n^{c(\xi)}}$. The new results quantify the loss uniformly and give a separate linear exponent under a resource bound.

- Part I replaces the fixed hierarchy by ordered groups and a clipped information estimate. Polynomial evaluation, seed doubling and a binary advice tree supply the key. Each comparison reports one entire current block and coherently recovers the preceding blocks.
- Section 7 disproves a general operator comparison involving $-2\operatorname{Li}_2(-x)$. The ratio is unbounded. For dimension 16, spacings 4 and 8 on the logarithmic scale give ratios in $(9.32989985,9.33)$ and $(11.8652,11.8653)$, respectively. The exact-compression result is a separate limiting argument.
- Part II uses a six-address query and a positive guessing estimate. Section 10 proves (B8) for a selected pair of advice labels in both orientations, including the regime $d\le(1-\epsilon)\log_2 n$ with fixed word length, exponentially many labels and $\log_2 N=\Theta(n)$.

## Reproduction and scope

The verifier runs with Python 3.8 or later and the standard library. Run the commands below in the repository before rebuilding the PDF. The manifest covers the other six files, including the hidden metadata file.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
~~~

To rebuild the manuscript, run `tectonic main.tex`. A rebuild can change PDF creation metadata and therefore its checksum.

The verifier runs 32 deterministic groups and exits with status zero on success. It uses integer and rational arithmetic.

| Checks | What is tested |
| --- | --- |
| Encryption and incidence | All 1,048,576 miniature encryptions, 16,777,216 independently decoded key–ciphertext pairs, posterior counts and eight centered Gram blocks |
| Cutoffs and recovery | A weighted Hardy integral, coarsening with cross term $3/25$, enumeration of hash collisions, incompatible projections and a marginal replacement example |
| Advice tree | Separate local views for 896 leaf, 1,856 left-child and 832 right-child traces, with a premature transmission rejected for each trace |
| Operators | Rational enclosures, isometry, tail identities and the unitary completion through output dimension 16 |
| Query and rank bounds | Small-field addresses, weighted ranks, a strict four-query gap, Frobenius orbits, counting injections, positive effects, selected kernels and fiber profiles |
| Parameters | Symbolic length inequalities and rounding examples. The two-query table is conditional on the existence of suitable matrices |

The finite examples do not implement the asymptotic encoder or the Bourgain–Yehudayoff construction. The entropy induction, the general operator growth and compression limit, both security theorems and (B8) are analytic. The constants are asymptotic and give no practical block-length estimate.

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

