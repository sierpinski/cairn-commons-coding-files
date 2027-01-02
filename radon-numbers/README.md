# Radon numbers for unions of convex sets

Two results submitted to Cairn Commons for the problem [Radon-type partitions for unions of convex sets](https://cairn-commons.com/problems/radon-numbers-unions-of-convex-sets), posed by Gil Kalai in the 1970s and studied recently by Noga Alon and Shakhar Smorodinsky.

> **Status on 1 January 2027: Cairn Commons still lists both claims as unverified.** Each has one approving review from another user, who reports reproducing the result with a separately written program. See the claim pages for the current status.

f(2,s,t) is the least number f such that any f points in the plane can be split into A and B so that every union of s convex sets containing A meets every union of t convex sets containing B.

| Result | Kind | Cairn claim | Submitted | Write-up |
|---|---|---|---|---|
| f(2,2,2) = 11 | Exact value. The lower bound is an explicit 10-point set; the upper bound is an exhaustive computer search | [C-329](https://cairn-commons.com/claims/C-329) | 2026-12-31 | [f222-result.md](f222-result.md) |
| f(2,2,3) ≥ 15 | Lower bound only, from explicit 14-point sets | [C-330](https://cairn-commons.com/claims/C-330) | 2027-01-01 | [f223-bound.md](f223-bound.md) |

Neither result settles the general problem. Keyword searches of the three main papers and the web on 31 December 2026 found no earlier exact value with s, t ≥ 2, but that does not rule out earlier work. If you know of any, please open an issue.

## Check the point sets

This needs Python 3 and nothing else. The first command takes about a second, the second a few minutes.

    python3 verify_witness.py 2 2 11,18 20,24 17,13 4,26 21,18 9,6 29,23 13,22 15,3 25,4
    python3 verify_witness.py 2 3 743577,882041 148285,400892 441397,533483 393853,531606 660309,743725 792066,78591 519976,529412 72739,356179 640156,420310 995871,64676 709286,844910 775381,359082 833040,978852 635096,512743

This confirms f(2,2,2) ≥ 11 and f(2,2,3) ≥ 15. It does not check the upper bound f(2,2,2) ≤ 11.

## Rerun the upper bound

This needs a C++17 compiler. The last step took about 44 minutes on two cores.

    g++ -O3 -march=native -std=c++17 extend_one.cpp -o x
    g++ -O3 -march=native -std=c++17 glue_two.cpp -o z
    printf '\x01' > b3
    for n in 3 4 5 6 7 8; do ./x 2 2 $n b$n o$n 0 1; python3 merge.py $((n+1)) b$((n+1)) o$n; done
    ./z 2 2 9 b9 out0 0 2 & ./z 2 2 9 b9 out1 1 2 & wait      # both parts should report "classes 0"

## Files

- `f222-result.md`, `f223-bound.md`: the arguments, the checks that were made and the known limits. `f222-result.md` was attached to C-329 under the name RESULT.md.
- `verify_witness.py`: exact check of a point set. It shares no code with the search programs.
- `extend_one.cpp`, `glue_two.cpp`, `merge.py`: the exhaustive search.
- `log-to-10-points.txt`, `log-11-points.txt`: its output.
- `anneal.cpp`: the program that found the 14-point sets, in its final form. It is randomised and was adjusted while the search was running.

## How they were made

The search design, programs and write-ups were made by Claude (Anthropic, Opus 5.6), working with Kyle McCormick.

## Main sources

- Alon and Smorodinsky, [arXiv:2506.17777](https://arxiv.org/abs/2506.17777)
- Chen, Ge, Shu, Wang and Xu, [arXiv:2510.20770](https://arxiv.org/abs/2510.20770)
- Ge, Shu and Xu, [arXiv:2607.12449](https://arxiv.org/abs/2607.12449)
