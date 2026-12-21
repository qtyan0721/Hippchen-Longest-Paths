# Verifying the two-sided bound

Read [the argument](TwoSided.md) first. It derives two necessary conditions on the exteriors of any counterexample, then gives a sufficient order condition for Hippchen’s conjecture. The conjecture in full remains open here.

## Scope of the checks

| File | What is established locally |
|---|---|
| [Indexed.lean](Indexed.lean) | An indexed simple path with a symmetric adjacency relation. From a prescribed contact one can reach an original end keeping at least as many edges as the first vertex has listed neighbors along the path. |
| [RunCounts.lean](RunCounts.lean) | Nine numerical implications in Sections 1–5, including the final product inequality. |
| [BothExteriors.lean](BothExteriors.lean) | Four numerical implications for Section 6, which treats one exterior at a time. |
| [test_two_sided.py](test_two_sided.py) | The two choices of jump in the contact construction, the necessity of a choice of end, the two tip exposures, the cycle used in a collision, and boundary values of the estimates. |

Use Lean 4.33.1 and Python 3.10 or later. The Lean files use the default imports only. Each includes an axiom query for every theorem.

```sh
cd two-sided
lean Indexed.lean
lean RunCounts.lean
lean BothExteriors.lean
python3 test_two_sided.py
```

The Lean checks returned only standard axioms. The [indexed path lemma on LTS Wiki](https://lefttoask.com/contribute/b5e1c660edfa5f690986) is marked unverified by that site. No formal verification of the full conjecture, the external bound, or the graph assignments is claimed.

The contact check covers 106,497 path, neighborhood and contact combinations through order 14. The splice checks cover 972 tip exposures and 7,695 collisions in the specified families. Each budget check considers 79,800 pairs of parameters at the least permitted connectivity. The product checks test 1,668,668 and 1,173,751 pairs respectively, at the smallest permitted factor values. They use exact integers and supplement the proof for arbitrary sizes.

## Questions for review

- Does each chosen presentation preserve the support and keep the other end when it is required to do so?
- Can two full runs use the same short run, especially when they are assigned from opposite sides?
- In Section 6, is each use of the bound on the second exterior delayed until the maximum order of a run there has been proved small?

The proof and verification code were written by OpenAI Codex at qtyan0721’s request. The independent review of the manuscript is pending. The appendix gives an exposition of the AFTD external path theorem, credited in the text.
