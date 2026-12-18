# ShortKeyDPF

**Logarithmic-Query Information-Theoretic PIR and Short-Key Full-Threshold Distributed Point Functions from PRGs**

[Yiping Liu](https://orcid.org/0009-0000-5127-7921) · Tsinghua University · <liu-yp23@mails.tsinghua.edu.cn>

**[Hexagon 2612.03547](https://hexagonmath.org/2612.03547)** · [PDF](paper/shortkeys.pdf) · [LaTeX](paper/shortkeys.tex) · [Theorem-to-Lean index](PROOFS.md) · [71 Lean 4 modules](https://github.com/He-Ren/ShortKeyDPF/tree/main/lean)

Section 7.1 of the [17 December 2026 preprint](https://hexagonmath.org/2612.03547v1) links to the Lean proofs and experimental code in this repository. To check a particular result, look up its theorem number in the [proof index](PROOFS.md) and follow the link to the Lean declaration. The reproduction instructions below explain how to replay all 71 modules.

This preprint has not been peer reviewed. The code is for research and is unsuitable for production use.

## What is proved

* For fixed m ≥ 2 and integer k ≥ 1, one round of linear PIR protects against every proper coalition. For 2^n database bits a constant C depending on m and k gives n ≤ q ≤ Cn query bits per server and B^k ≤ C·2^n for the reply length B. The theorem includes a separate arbitrary-length version and a counting lower bound. For two servers, Paper.short_two uses $K=12k\lceil\log_2(4k)\rceil$, $D_0=K(\lceil\log_2 K\rceil+7)$ and $C_2(k)=5\cdot2^{D_0}+2^K$. This gives $\log C_2(k)=O(k\log^2(2k))$.
* [Appendix A](paper/folding.tex) compares an earlier share-by-share PIR derivation with [Zyskind's preprint](https://hexagonmath.org/2612.02062v1), first posted on 14 December 2026. Both give total communication $2^{O_m((\log\log N)^2)}$. The direct variant uses the row theorem of Ragavan and the same local separation as Zyskind. It offers no improvement over that communication bound. Zyskind also obtains a near-linear server time guarantee. His [15 December follow-up](https://hexagonmath.org/2612.02388v1) achieves the same communication bound with polynomial preprocessing and $O_{m,\eta}(N^\eta)$ online time. Its logarithmic table addresses are individual probes. The short-query theorem here bounds the entire query to each server. Only the components listed in the proof index are machine-checked for Appendix A.
* Algorithm 1 uses a dealer and independently generated two-party vector keys on every directed edge. Each party gets 2(m−1)(κ+q(κ+2)+B) bits. It is polynomial-time in the seed length κ for each fixed polynomial domain cap. The constants are large and the local algorithm enumerates the query alphabet. A shared tree traversal uses $2(m-1)(2^{q+1}-1)$ long-generator calls per party, counting one call per node including leaves.
* Algorithm 2 shares the right roots recursively and fingerprints the common corrections. A key uses at most 5(n+1+mκ) bits. The guarantee is about communication. Repair, inversion and evaluation may take exponential work. Section 5.4 gives a vector extension that appends the outer correction separately. Its security argument is in the paper. The Lean check for this extension covers the additional length inequality.
* Each DPF yields a one-round computational PIR with one bit returned by each server. The uncompiled, linear PIR has perfect query privacy and a longer answer.
* [Section 6](paper/fss.tex) applies the prefix reduction of Boyle, Gilboa and Ishai to XOR-valued comparisons, closed intervals, sparse functions and one-dimensional bins. With $n=\log_2 N$ and one output bit, comparisons and ranges cost $O_{m,\varepsilon}(\kappa n^2+N^\varepsilon)$ bits per party using Algorithm 1, or $O(n^2+m\kappa n)$ using Algorithm 2. For each fixed cap $N\le\kappa^c$, the first bound becomes $O_{m,c}(\kappa n^2)$. Vector costs are explicit in the paper. XOR shares do not give integer addition with carries or general circuit FSS.

Security is for the joint keys of a fixed proper coalition. The Lean results reduce its advantage to gaps of explicit PRG tests. No one is given free access to slow evaluation. The formal development includes exact finite results and operation counts. It does not mechanize asymptotic machine classes, the Python runtime, or the security of any particular primitive.

## Reproduce

Run commands from this directory with Python 3.10 or newer. The experiments need only the standard library. A prepared installation of Lean 4.19.0 and mathlib v4.19.0 is the fastest way to replay the proof.

~~~sh
python -B tools/experiments.py
python -B tools/verify.py --lean /path/to/lean --mathlib /path/to/mathlib -j 3
python -B tools/paper.py
~~~

To check the files against the release manifest, run `python -B tools/integrity.py` before rebuilding the PDF. After rebuilding, byte-level checks of the PDF may differ because of metadata.

The last command in the code block uses pdfLaTeX with the packages listed in the preamble. It runs three passes, checks the log and replaces the local PDF. Test programs may print different elapsed times. The deterministic wire test uses explicit fixed tapes. Some supplementary tree checks draw fresh example roots.

### Using Lake on a fresh machine

Install elan and Python, then obtain the pinned dependency and its cache. The first two Lake commands need network access and sufficient space for mathlib. The replay itself uses the installed objects.

~~~sh
cd lean
lake update
lake exe cache get
lake env python -B ../tools/verify.py -j 3
~~~

For a conventional build, run `lake build` in the same folder. The verifier also checks axiom reports and makes a new object directory under `build/` on each run. It never needs the previous project's object files.

## Evidence

* [Experiment log](reports/experiments.txt) covers the parity construction, queries, edge keys, recursion, finite hybrids, the supplementary direct folding test, full-tree traversal, vector payloads and exhaustive prefix and closed-interval checks.
* [Lean replay](reports/lean.txt) records strict compilation and the reported axiom dependencies. The [proof index](PROOFS.md) covers 71 modules and 349 named dependency reports. The new proofs include generic vector reconstruction, product hybrids, repair losses, finite key bounds and counts of specified operations. Applying the hybrid interfaces to the two concrete FSS instantiations and interpreting the resulting costs asymptotically remain paper arguments.
* [Paper build](reports/paper.txt) records the PDF check. The [reference check](reports/references.md) links the citations to the corresponding sources and passages.
* [SHA-256 manifest](reports/SHA256SUMS) covers sources, the PDF, the scripts and the other reports. Paths are relative to the repository root.

The logs come from a local replay with a prepared Lean/mathlib installation. The repository does not include third-party libraries or build products other than the paper PDF and verification reports.

## Attribution

In December 2026, Yiping Liu set the research direction and goals, supervised the project and lightly edited the presentation. The OpenAI Codex assistant, called GPT-6.3 Astra in this project, developed the original ideas, performed the mathematical derivations and calculations, wrote and ran the experiments, authored the Lean 4 proofs and drafted the paper. GPT-6.3 Astra and Gemini 4 Neon provided feedback on the presentation. Section 7 specifies the scope of the Lean verification. Yiping Liu takes full responsibility for the paper and its submission. The cited constructions and prior results are due to their respective authors.
