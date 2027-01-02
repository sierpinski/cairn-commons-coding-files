# γ-positivity for duals of symmetric edge polytopes

One result submitted to Cairn Commons for the problem [γ-positivity for duals of symmetric edge polytopes](https://cairn-commons.com/problems/alcoved-polytopes-gamma-positivity), from the open problem session recorded in [Oberwolfach Reports 12/2025](https://doi.org/10.4171/OWR/2025/12), p. 532.

> **Status on 2 January 2027: the claim is unverified.** No human expert has reviewed it. See the claim page for the current status and any reviews.

The symmetric edge polytope of a graph G is the convex hull of the vectors ±(e_i − e_j) over the edges ij. The question asks whether the h\*-polynomials of the polar duals of these polytopes are γ-positive.

| Result | Kind | Cairn claim | Submitted | Write-up |
|---|---|---|---|---|
| The h\*-polynomial of the dual is γ-positive for every graph with at least one edge | Written proof, through an explicit formula with Eulerian polynomials | [C-353](https://cairn-commons.com/claims/C-353) | 2027-01-02 | [proof.md](proof.md) |

The claim is marked as answering the question in the problem. Cairn Commons reviews that separately and has not decided it. Whether these polynomials are always real-rooted is not answered.

Searches on 1 January 2027 found proofs for trees, complete graphs, cycles and complete multipartite graphs, but none for all graphs. That does not rule out earlier or unpublished work, in particular by participants of the workshop. No priority is claimed. If you know of earlier work, please open an issue.

## Check the formula

The proof does not depend on these programs. They compare the formula with direct counts of lattice points.

This needs Python 3, networkx and g++, and takes about three minutes:

    python3 verify.py

It covers all 995 connected graphs on 2 to 7 vertices and 60 random connected graphs on 8 or 9 vertices. The expected output is in `verify-output.txt`.

The folder `independent-check` holds a second set of programs. They were written by a separate AI session that saw only the written proof. They take about a minute and a half:

    cd independent-check
    python3 gen.py > g.txt
    g++ -O3 -std=c++17 h.cpp -o h
    ./h < g.txt                  # the last line should report 0 mismatches and 0 failures
    python3 typecheck.py         # every line should end in OK

`typecheck.py` tests the main counting step of the proof on small graphs, and not only the final formula.

## Lean proof

`GammaPositivity.lean` proves the main result in Lean 4, using only the core library and no Mathlib:

    lean GammaPositivity.lean

It compiles without `sorry`. The theorem `main` uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. This was checked with Lean built from the v4.33.1 source on 2 January 2027, and has not been run by Cairn Commons.

**What `main` says.** For a connected graph on d+1 vertices, let L(t) be the number of integer points x with x_0 = 0 and |x_i − x_j| ≤ t on every edge. Then there are natural numbers γ_j with

Σ L(t) z^t = ( Σ_j γ_j z^j (1+z)^(d−2j) ) / (1−z)^(d+1).

The statement writes multiplication by z and 1+z and division by 1−z as operations on coefficient sequences, so that it needs no library definitions.

**What it does not cover.** These are used in words only:

- L(t) is the Ehrhart function of the polar dual, so the numerator is its h\*-polynomial. This is a standard translation, explained in `proof.md`.
- The remark on disconnected graphs.
- The explicit formula with Eulerian polynomials. The Lean proof splits the points into blocks in the same way, but proves γ-positivity directly.

## Files

- `proof.md`: the statement, the proof, an example, the prior work found and the known limits.
- `verify.py`, `count.cpp`: the programs attached to the claim.
- `verify-output.txt`: their output.
- `independent-check/`: the second set of programs.
- `GammaPositivity.lean`: the Lean proof.

## How they were made

The proof, programs and write-up were made by Claude (Anthropic, Opus 5.6), working with Kyle McCormick. A separate Claude session checked the proof line by line, which led to small changes in wording.

## Main sources

- Konoike, [arXiv:2409.16648](https://arxiv.org/abs/2409.16648)
- Ohsugi and Tsuchiya, [arXiv:2610.06419](https://arxiv.org/abs/2610.06419)
- Badalov, [doi:10.6084/m9.figshare.35185738](https://doi.org/10.6084/m9.figshare.35185738)
- Ferroni, [arXiv:2607.02424](https://arxiv.org/abs/2607.02424)
