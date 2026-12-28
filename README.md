# Circuit Treewidth Lower Bounds for Recognizing Low-Complexity Boolean Functions

James W. E. Kavanagh · preprint and verification package · version 1.0.0

[alphaXiv preprint](https://www.alphaxiv.org/abs/2612.circuit-treewidth-lower-bounds) · [DOI: 10.83249/4z4e-wp93](https://doi.org/10.83249/4z4e-wp93) · [Citation](#citation)

[Paper](Recognition.pdf) · [TeX](Recognition.tex) · [Bibliography](references.tex) · [Results](reference/results.json)

A finite binary circuit reads D = 2ⁿ bits, one shared raw source per position. The graph consists of source and gate vertices with undirected operand edges. The reader accepts a set A containing every truth table realizable by at most s gates. All 16 binary masks are allowed, with repeated pins, free constants, unrestricted fan-out and one unsigned selected output. Reader size is unrestricted.

For n ≥ 2³² and s ≥ n², if |A| ≤ 2ᴹ and D + kM ≤ kD for a positive integer k, then every width-w tree decomposition satisfies

    s ⌈log₂ s⌉ ≤ 6144 k² (w + 1).

This yields the fixed-deficit result for every constant 0 < δ < 1 by taking k = ⌈2/δ⌉ for sufficiently large n. The allowed fraction of all truth tables is at most 2^(−δD). The finite theorem has no sublinear growth assumption. The exact application and asymptotic prefix statements use s log₂ s = o(D).

The companion inequalities bound the number of prefix cuts of small triangular order. They imply lower bounds on all support ranks and rectangle covers, with different rates for sublinear log-cardinality and a fixed relative deficit.

## Reproduction

Use Windows x64, Git, Python 3.14 (tested on 3.14.3), elan and the Lean 4.37.0-rc1 Windows toolchain. Extract to a short local path. Preserve source bytes. In PowerShell from this directory run

```powershell
python -X utf8 -B check.py
elan toolchain install leanprover/lean4:v4.37.0-rc1
python -X utf8 -B fetch.py
python -X utf8 -B replay.py replay1
python -X utf8 -B check.py replay1
```

The setup step uses the network for Lake and the Mathlib cache. It requests the Mathlib modules imported by the project and their transitive dependencies. If you already have the exact manifest's clean Git checkouts and build caches, skip fetch.py and set `$env:MCSP_PACKAGES` to the absolute packages directory containing mathlib, batteries and the other packages. The first recorded run used preinstalled dependencies. The second used fetch.py in an empty dependency directory and the official binary cache with the pinned Lean toolchain already installed. Both runs rebuilt all project modules from source. Use a new output directory each time. No copy of this project's oleans is needed. Keep only one verification job running. The Windows launcher uses a per-checkout lock, one Lean thread per compilation, a 5 GiB job commit cap, a stop at 97% of that cap, a 3 GiB reserve for both physical memory and available commit, and a 1,800 second timeout per invocation. On failure inspect the named stdout, stderr and guards.json. The lock does not coordinate other checkouts.

The runner verifies the installed toolchain string and the nine package revisions and tracked cleanliness before compilation. It builds all project modules in a fresh temporary directory using only that directory and the external build caches on LEAN_PATH. It checks the sources and package state again and compares 159 printed axiom reports to [the reference](reference/audit.json). [Audit.lean](Audit.lean) traverses the used constants of all 953 project declarations including generated declarations, reaching 19,763 constants. The only axioms encountered are propext, Classical.choice and Quot.sound. [The trace](reference/closure.stdout) includes imported modules and theorem names. This is an environment traversal with the pinned Lean kernel and libraries trusted. It is neither an independent kernel implementation nor a rebuild of the toolchain or third-party dependencies. The comparison checks accidental changes against the supplied inventory. It does not authenticate the archive.

For the paper run `tectonic -X compile Recognition.tex` with the standard TeX bundle. The bibliography is included directly. No BibTeX pass is needed. The PDF can vary by engine, fonts or timestamps.

## Statement correspondence

Namespaces below are under Research. Start in [DensityMain](Research/Circuits/DensityMain.lean) and [PrefixMain](Research/Circuits/PrefixMain.lean). Every named report is in [audit.json](reference/audit.json).

| Paper | Formal source and role |
| --- | --- |
| Model | Foundations/B2.Circuit and MCSP for the inner cap. DensityNet defines SeparatorRank.Net, inputs and Decomposition. WidthTransfer.feed uses a bijection from addresses to raw vertices. |
| Theorem 1 | DensityMain.tradeoff, DensityBound.deficit and DensityMain.density. Integer cap exponent M, integer reciprocal k. |
| Theorem 2 | PrefixMain.sharp and fraction. P is monotone with cardinality i at every index i through D, encoding any order. T is any weak-cut subset with m following positions. All displayed finite denominators are cleared. PrefixMain.rank and cover convert small rank or a small cover into PrefixCharge.Small. |
| Lemma 3 | DensityMean.mean uses rational arithmetic. DensityStep.charge and step, DensityCut.inject and rectangle, PrefixCharge.fibers, charge and window give the required multiplicative inequalities. |
| Lemma 4 and Proposition 5 | SeparatorRank.Net.spliceEval and spliceRecord, separatorRank, balancedBag and balancedRank. Exchange.sharp verifies the identity example after column relabeling. |
| Lemmas 6 and 7 | LookupBank.physical and readBit, FullLookup.realize and scale, SquareCap.parameters and PrefixBank.bank. The sharp prefix proof pays for the lookup with r² gates where n ≤ r and r² ≤ s. |
| Occupancy bounds | HashLoad.half, collision and load, PrefixLoad.second and many, PrefixBank.active. Linear maps need no offset. |
| Lemma 8 | DensityPieces.divide and pieces split on marked inputs and aggregate a common seed recursively. The proof tracks the sum of boundary charges directly. |
| Prefix summation | PrefixOrder.chain, total and exceptional telescope disjoint windows and group starts by residue. |
| Lemmas 9 and 10 | DiagramCount.bitCount and TrieStep.decideList with LiveWires.Built and the linear bag order in PathStep. |
| Theorem 11 | DensityMain.density combined with DiagramCount.bitCount and MinimumPath.upper, MinimumWidth.upper. Separate direct finite square results are MinimumPath.sharp and theta, MinimumWidth.sharp and theta. |

The target statements are finite. The conversion to asymptotic notation, rounding to real δ and ε, the free-prefix and product counterexamples, the ordinary tree interpretation, comparisons with literature and publication judgments are outside the kernel statements. Neither the finite statements nor the review establish priority. A clean replay is evidence for the supplied Lean definitions. Human review of the correspondence remains important.

## Citation

Cite the preprint for the mathematical results. For the verification software, see [CITATION.cff](CITATION.cff).

```bibtex
@misc{kavanagh2026treewidth,
  author = {Kavanagh, James W. E.},
  title = {{Circuit Treewidth Lower Bounds for Recognizing Low-Complexity Boolean Functions}},
  year = {2026},
  publisher = {alphaXiv},
  note = {Preprint},
  doi = {10.83249/4z4e-wp93},
  url = {https://www.alphaxiv.org/abs/2612.circuit-treewidth-lower-bounds}
}
```

## Licensing

The Lean development, scripts and build configuration are licensed under [Apache 2.0](LICENSE). The paper and its TeX sources are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) for attribution.

## Provenance

The exact-membership and separator material extends an earlier internal draft. The three sources B2, DiagramCount and LookupBank and the verification infrastructure have antecedents in the author's dense MCSP release. See [NOTICE](NOTICE). The paper credits the ordered-width method of Hongmin Li. OpenAI Codex assisted with mathematical research, proof development, automated adversarial checks, literature assessment and writing. The alphaXiv preprint does not imply peer review.
