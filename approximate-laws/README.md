# Short approximate laws of small groups

One result submitted to Cairn Commons for the problem [Short approximate laws on S_n and SL_n(2)](https://cairn-commons.com/problems/approximate-laws-symmetric-group), posed by Sean Eberhard in [Oberwolfach Reports 17/2024](https://doi.org/10.4171/OWR/2024/17).

> **Status on 1 January 2027: the claim is unverified.** Nobody has reviewed or reproduced it yet. See the claim page for the current status.

An approximate law of a finite group G is a nontrivial reduced word w(x,y) with w(g,h) = 1 for at least 99% of all pairs (g,h) in G × G.

| Result | Kind | Cairn claim | Submitted | Write-up |
|---|---|---|---|---|
| The shortest approximate law of S_5 has length 38 | Exact value. The upper bound is an explicit word with a short proof; the lower bound is an exhaustive computer search | [C-334](https://cairn-commons.com/claims/C-334) | 2027-01-01 | [s5-result.md](s5-result.md) |

The word is the reduced form of [x⁵, y⁻¹x⁻¹²y]. It holds on every pair, so it is also an exact law of S_5.

This does not settle the general problem. Searches on 1 January 2027 found no published value for S_5, but that does not rule out earlier work. In particular, the full text of Gimadeev and Vyalyi, [Identical relations in symmetric groups and separating words with reversible automata](https://doi.org/10.1007/978-3-642-13182-0_14) (2010), could not be accessed. No priority or record status is claimed. If you know of earlier work, please open an issue.

## Check the word

This needs Python 3 and numpy, and takes under a second.

    python3 check38.py

It confirms that the word holds on all 14,400 pairs. It does not check that nothing shorter works.

## Rerun everything

This needs g++ with C++17, Python 3, numpy and about 3 GB of memory.

    python3 run_all.py           # full check, about 35 minutes on two cores
    python3 run_all.py --quick   # partial check, lengths up to 34 only, about 3 minutes

Each result is printed beside the expected one. The quick mode does not cover the full claim.

## Files

- `s5-result.md`: the argument, the checks that were made and the known limits, including one accidental fingerprint match in an earlier run.
- `run_all.py`: runs all of the programs below.
- `gen.py`: builds the group table and the classes of pairs.
- `search.cpp`: the exhaustive search.
- `indep5.cpp`: a second program for the lower bound. It shares no code or data with the search.
- `check38.py`: checks the word directly.
- `brute_force_control.py`: a brute-force comparison on S_4 that tests the search method.
- `full-run-log.txt`: the output of a full run.

## How they were made

The search design, programs and write-up were made by Claude (Anthropic, Opus 5.6), working with Kyle McCormick.

## Main sources

- Bulatov, Karpova, Shur and Startsev, [arXiv:1609.03199](https://arxiv.org/abs/1609.03199)
- Beker, Milićević and Mrazović, [arXiv:2607.08557](https://arxiv.org/abs/2607.08557)
- Kozma and Thom, [arXiv:1403.2324](https://arxiv.org/abs/1403.2324)
