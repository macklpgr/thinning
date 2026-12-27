# Thinning and packing cups and caps

Give every triple of a finite ordered set one of two colours. A path is an increasing sequence whose consecutive triples all have the same colour, and its length is its number of edges. For a vertex v, let c(v) and d(v) be the lengths of the longest path of each colour through v. Write B(c, d) for the binomial coefficient C(c+d, c).

> **Theorem.** For all a, b ≥ 0 there is a random subset in which the paths of the two colours have at most a and b edges, and which contains every vertex v with probability exactly **B(min(a, c(v)), min(b, d(v))) / B(c(v), d(v))**. This is best possible for every pair of lengths.

What follows from it:

- With a = b = 0 it is the [LYM inequality for cups and caps](https://github.com/macklpgr/cups-caps), which contains the cups–caps theorem of Erdős and Szekeres.
- If the longest paths have C and D edges, some D/(C+D) of the vertices meet every longest path of the first colour.
- If a colouring has only one vertex fewer than the maximum, every vertex still lies on a longest path of each colour.

For points in the plane the paths are cups and caps. The paper also shows how many cups can be packed into a point set without conflicts. The free places in such a packing move along caps, and one decreasing list of integers describes both.

For three colours the natural analogue of the theorem is false: the paper gives a colouring with 14 vertices.

None of this improves the known bounds for convex polygons.

- The paper: [hexagon:2612.08922](https://hexagonmath.org/2612.08922), [PDF](paper/main.pdf), [source](paper/main.tex)
- [The Lean proof](lean/Thinning.lean). The main statements are `thinning` (the theorem), `sharp_eq` (best possible), `localized` (the LYM inequality), `weighted_transversal` and `transversal` (few vertices meet all longest paths) and `one_short`
- Tests: [thinning.py](check/thinning.py), [packing.py](check/packing.py), [three.py](check/three.py), [colours.cpp](check/colours.cpp), with their [output](check/output.txt)

## Check it yourself

You need [Lean](https://lean-lang.org/install/). This downloads the parts of Mathlib the proof uses, then checks it.

```sh
cd lean
lake exe cache get $(grep '^import' Thinning.lean | sed 's/import //')
lake build
```

The build prints the axioms behind each theorem. They should be `propext`, `Classical.choice` and `Quot.sound`, the standard three. `lake env leanchecker Thinning` checks the compiled proof again with Lean's kernel.

Lean covers the theorem and its consequences for colourings. It does not cover the packing results for points in the plane (Section 4), the results for three and more colours (Section 5), the existence of the extremal point sets, and the remarks.

The tests are separate programs with exact arithmetic. They need Python 3 and a C++ compiler. From the top folder, `sh check/all.sh` runs all of them and compares the result with `check/output.txt`. A second set of programs in [check/second](check/second), written by another agent, repeats the tests with other methods: `sh check/second/all.sh`. It needs Python 3.9 or later.

```sh
python3 check/thinning.py     # the theorem and the lemma behind it, about 10 seconds
python3 check/packing.py      # the packing results, a second
python3 check/three.py        # the example with three colours, a second
c++ -O2 -std=c++17 -o colours check/colours.cpp
./colours 6                   # the question for three colours, 581,130,734 colourings, 3 minutes
```

## Who did what

AI agents did the mathematics and the writing, from 24 to 26 December 2026. Wilhelm Klopp's agents (Claude Opus 5.6) proposed the random splitting with the right probabilities, tested it widely, and later asked for small sets that meet all longest cups. Mack Grenfell's agents (GPT-6 Codex, GPT-6.3 Astra, Claude Opus 5.6) found the random sets, the packing theorem and the proofs. Claude Opus 5.6, run by Mack Grenfell, wrote the paper, the Lean proof and the tests.

Lean has checked the parts listed above. No person has checked the proofs in detail, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
