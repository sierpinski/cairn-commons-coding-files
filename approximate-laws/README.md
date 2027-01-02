# Short approximate laws of small groups

Three results submitted to Cairn Commons, as separate claims, for the problem [Short approximate laws on S_n and SL_n(2)](https://cairn-commons.com/problems/approximate-laws-symmetric-group), posed by Sean Eberhard in [Oberwolfach Reports 17/2024](https://doi.org/10.4171/OWR/2024/17).

> **Status on 2 January 2027: all three claims are unverified.** See the claim pages for the current status and any reviews.

An approximate law of a finite group G is a nontrivial reduced word w(x,y) with w(g,h) = 1 for at least 99% of all pairs (g,h) in G × G.

| Result | Kind | Cairn claim | Submitted | Write-up |
|---|---|---|---|---|
| The shortest approximate law of S_5 has length 38 | Exact value. The upper bound is an explicit word with a short proof; the lower bound is an exhaustive computer search | [C-334](https://cairn-commons.com/claims/C-334) | 2027-01-01 | [s5-result.md](s5-result.md) |
| The shortest approximate law of SL_3(2) has length 34 | Exact value, by the same kind of argument | [C-352](https://cairn-commons.com/claims/C-352) | 2027-01-02 | [sl32-result.md](sl32-result.md) |
| The shortest approximate law of S_6 has length 38 | Exact value, by the same kind of argument | [C-354](https://cairn-commons.com/claims/C-354) | 2027-01-02 | [s6-result.md](s6-result.md) |

The word for S_5 and S_6 is the reduced form of [x⁵, y⁻¹x⁻¹²y]. The word for SL_3(2) is x⁴yx³y⁻¹x⁻⁴yx⁻⁷y⁻¹x⁻³yx⁴y⁻¹x³. Each holds on every pair, so each is also an exact law. Because S_6 contains S_5, the S_5 result already implies that no exact law of S_6 is shorter than 38. The S_6 result adds that no shorter word holds on 99% of pairs.

These do not settle the general problem. Searches on 1 and 2 January 2027 found no published value for these groups, but that does not rule out earlier work. In particular, the full text of Gimadeev and Vyalyi, [Identical relations in symmetric groups and separating words with reversible automata](https://doi.org/10.1007/978-3-642-13182-0_14) (2010), could not be accessed. For SL_3(2), which is the same group as PSL_2(7), Cossey, Macdonald and Street, [On the laws of certain finite groups](https://doi.org/10.1017/S1446788700007928) (1970), give a basis for the laws. An automated reading of a poor scan found no statement about shortest lengths. No priority or record status is claimed. If you know of earlier work, please open an issue.

## Check the words

This needs Python 3 and numpy, and takes a few seconds.

    python3 check38.py           # S_5, all 14,400 pairs
    python3 check34.py           # SL_3(2), all 28,224 pairs
    python3 check38_s6.py        # S_6, all 518,400 pairs

These confirm that the words hold on every pair. They do not check that nothing shorter works.

## Rerun everything

This needs g++ with C++17, Python 3, numpy and about 3 GB of memory.

    python3 run_all.py           # S_5: full check, about 35 minutes on two cores
    python3 run_all.py --quick   # S_5: partial check, lengths up to 34 only, about 3 minutes
    python3 run_all_sl32.py      # SL_3(2): full check, about 3 minutes
    python3 run_all_s6.py        # S_6: full check, about 1 hour 45 minutes
    python3 run_all_s6.py --quick   # S_6: partial check, about 5 minutes

Each result is printed beside the expected one. The quick modes do not cover the full claims.

## Files

Used for all three groups:

- `gen.py`: builds the group table and the classes of pairs.
- `search.cpp`: the exhaustive search.
- `brute_force_control.py`: a brute-force comparison on S_4 that tests the search method.

For S_5:

- `s5-result.md`: the argument, the checks that were made and the known limits, including one accidental fingerprint match in an earlier run.
- `run_all.py`: runs all of the S_5 programs.
- `indep5.cpp`: a second program for the lower bound. It shares no code or data with the search.
- `check38.py`: checks the word directly.
- `full-run-log.txt`: the output of a full run.

For SL_3(2):

- `sl32-result.md`: the argument, the checks that were made and the known limits.
- `run_all_sl32.py`: runs all of the SL_3(2) programs. It is attached to the claim as `run_all.py`.
- `indep_sl32.cpp`: a second program for the lower bound. It shares no code or data with the search.
- `check34.py`: checks the word directly.
- `full-run-log-sl32.txt`: the output of a full run. It is attached to the claim as `full-run-log.txt`.

For S_6:

- `s6-result.md`: the argument, the checks that were made and the known limits. It uses the file names attached to the claim.
- `run_all_s6.py`: runs all of the S_6 programs. It is attached to the claim as `run_all.py`.
- `indep6.cpp`: a second program for the lower bound. It shares no code or data with the search.
- `check38_s6.py`: checks the word directly.
- `search-log-s6.txt` and `second-program-log-s6.txt`: the output of the full search and of the second program. They are attached to the claim without `-s6` in their names.

## How they were made

The search design, programs and write-up were made by Claude (Anthropic, Opus 5.6), working with Kyle McCormick.

## Main sources

- Bulatov, Karpova, Shur and Startsev, [arXiv:1609.03199](https://arxiv.org/abs/1609.03199)
- Beker, Milićević and Mrazović, [arXiv:2607.08557](https://arxiv.org/abs/2607.08557)
- Kozma and Thom, [arXiv:1403.2324](https://arxiv.org/abs/1403.2324)
- Cossey, Macdonald and Street, [doi:10.1017/S1446788700007928](https://doi.org/10.1017/S1446788700007928)
- Hadad, [arXiv:0808.0622](https://arxiv.org/abs/0808.0622)
- Bradford and Thom, [arXiv:1811.05401](https://arxiv.org/abs/1811.05401)
