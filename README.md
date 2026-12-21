# On two longest paths in a k-connected graph

[Read the preprint (PDF)](Hippchen.pdf) · [LaTeX source](Hippchen.tex) · [日本語の研究ノート](Contacts_JA.md) · [Exact verification archive](Hippchen10.zip)

Research preprint, version 2, 21 December 2026, by qtyan0721 with OpenAI Codex. The manuscript and computations await independent review. The full conjecture is open in this work.

Hippchen's conjecture asks whether two longest paths in a finite simple $k$-connected graph must share at least $k$ vertices. Write $t$ for the number shared. Length counts edges and order counts vertices.

## Supplement on the order bound

[Two-sided counting for a pair of longest paths](two-sided/TwoSided.md) gives a separate proof for $k\ge13$ covering $n\le 2(r+2)(k+1-r)-k-2$ with $r=\lfloor(5k+22)/26\rfloor$. It also gives minimum path orders in both exteriors of a hypothetical counterexample. The supplement awaits independent review. Its [reproduction notes](two-sided/README.md) distinguish the checked lemmas from the graph arguments.

## Results and scope

| Paper | Claim in the preprint | Evidence |
|---|---|---|
| Sections 2–5 | $t\ge\min\{k,10\}$ for arbitrary graph order | Mathematical reduction plus exact C++ enumeration |
| Section 6 | For $k\ge7$ and $h=\lfloor(k+11)/8\rfloor$, the conjecture holds for $n\le 2(h+2)(k+1-h)-k-2$ | Path rotations, a gap argument and the external path circumference bound cited in the paper |
| Section 7 | A dense set and a long cycle through an exposable vertex occur in a common block under the stated counterexample hypotheses | Mathematical argument |
| Section 8 | A minimal dense set has at most a matching off a longest marked cycle if $c<2d-2$. It is independent there if also $c<3\lceil d/2\rceil$ | Mathematical argument and examples showing sharpness of both thresholds |

Here $c$ denotes the length of the longest cycle visiting a marked vertex. The last result uses edges with at least one marked endpoint. Its hypotheses and the distinction between arbitrary and minimal sets matter. The extremal examples concern marked graphs, without a pair of longest paths realizing the marking.

[MinimumOverlap.md](MinimumOverlap.md) gives the exact least number of vertices outside the cycle when $d=2a-1$, $a\ge5$, and the overlap is exactly $a$. For $d=25$ and 13 common vertices this minimum is 144 at lengths 36–38, and 72 at lengths 39–47. Both counts are attained in the marked-graph setting.

[ContactBounds.lean](ContactBounds.lean) gives 19 checked arithmetic and cut lemmas for the contact argument. The final namespace treats version 2. Its premises state the graph inequalities that still require a mathematical proof. The [corresponding LTS Wiki entry](https://lefttoask.com/contribute/189777cec2cfba21294e) is marked unverified by the site. The local check used Lean 4.33.1 and the standard Lean axioms.

## Reproduction

Use a clean directory with GNU C++20 and Python 3.10 or newer. Keep assertions enabled.

```sh
unzip Hippchen10.zip
(cd Hippchen10 && sha256sum -c SHA256SUMS && bash run.sh)
python3 test_contacts.py
python3 test_overlap.py
```

The ten-site check enumerates 362,880 orders and 4,975 representatives, consumes 7,338 initial and 25 final certificates, and reports zero remaining states. The independent Python code checks the orbit count and certificate identities, leaving the soundness of the whole pruning algorithm to the paper and code review. The contact script checks selected numerical consequences and extremal examples.

[Hippchen10.cpp](Hippchen10.cpp) and [Hippchen10.lean](Hippchen10.lean) are convenient copies of the archive sources. To check the selected Lean lemmas use Lean 4.33.1 and `lean Hippchen10.lean` and `lean ContactBounds.lean`. No full formalization of the main theorems is claimed. To regenerate the paper run `tectonic Hippchen.tex`.

## Japanese notes and provenance

- [Hippchen10_JA.md](Hippchen10_JA.md) gives detailed earlier arguments, including the density and block proof.
- [BlockIntersection_JA.md](BlockIntersection_JA.md) handles zero or one contact. Its final question is taken up in [Contacts_JA.md](Contacts_JA.md) and Section 8 of the paper.
- The [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/331105) concerns normalization of the path endpoints and case splitting. Its scope does not include verification of the preprint.

Version 2 strengthens the off-cycle matching conclusion from $c<2d-6$ to $c<2d-2$. Both strict inequalities in Section 8 are sharp even at $d=25$. At length 39 the example leaves 36 independent edges, and at length 48 the other example leaves 48 triangles. These are obstructions to strengthening the marked-graph statement alone.

The [helper file on LTS Wiki](https://lefttoask.com/contribute/0603171a2bb392176ba7) contains the list reachability argument and counting lemmas. The site lists contributed files as unverified. The [first version of this preprint](https://github.com/qtyan0721/Hippchen-Longest-Paths/tree/acfd8ce2f4ca6fa01c0c7c77a44aa8865fa8ae53) is retained in the commit history.

The bibliography credits earlier work including Gutiérrez and Valqui, Stewart and Thompson, Fan, and the AFTD project. The results are presented for scrutiny, without a claim of priority over all parallel work.
