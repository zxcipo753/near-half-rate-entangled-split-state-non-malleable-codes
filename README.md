# Near-Half-Rate Classical Split-State Non-Malleable Codes Against Arbitrary Entangled Quantum Tampering

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu**  
v1.0.0 · December 31, 2026

For every fixed rational $0 < \xi < 1/2$ and all sufficiently large $n$, the code stores $\lceil(1-2\xi)n\rceil$ payload bits in two classical $n$-bit states. It has perfect correctness and stretched-exponential error against noncommunicating local quantum operations sharing arbitrary entanglement. A single simulator for each strategy works for every payload. The guarantee concerns the decoded classical output.

## Manuscript and verification

[`main.tex`](main.tex) contains the construction, proofs and bibliography. [`verify.py`](verify.py) runs deterministic finite checks with Python 3.9 or later and the standard library. From the repository root, run

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error ./verify.py
```

A successful run prints a JSON summary for 13 test groups followed by `PASS - exact finite checks only` and exits with status 0. The verifier checks the reported counts against exact values.

For the miniature code, the forward loop checks all 1,048,576 encryptions. The reverse loop independently decodes all 128 ciphertexts under each of 131,072 keys, checking all 16,777,216 pairs, including rejections. Other tests cover exact matrix and probability examples and the order of transmissions in a toy alternating-extraction schedule. The coherent seed transfer bound, transcript conditioning and dimension-independent security guarantee are proved analytically in the manuscript.

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
