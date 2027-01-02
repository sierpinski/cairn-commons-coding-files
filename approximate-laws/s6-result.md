# Shortest 99% approximate law of S_6 has length 38

Capital letters are inverses and [a,b] = a b a^-1 b^-1. |S_6 x S_6| = 518400, so an approximate law may fail (w(g,h) != 1) on at most 5184 pairs.

## Upper bound (by hand)
Let z = y^-1 x y and W = [x^5, z^-12], of reduced length 5+1+12+1+5+1+12+1 = 38:

    xxxxx Y XXXXXXXXXXXX y XXXXX Y xxxxxxxxxxxx y

Every element of S_6 has order 1, 2, 3, 4, 5 or 6, so its order divides 5 or 12. x and z are conjugate, so they have the same order. If it divides 5 then x^5 = 1; if it divides 12 then z^12 = 1. Either way W = 1, so W holds on all 518400 pairs. (check38_s6.py tests a cyclic rotation of W on every pair.)

## Lower bound: nothing of length <= 37
1. If f is an automorphism of S_6, then w(f(g), f(h)) = f(w(g,h)). So w fails on all or none of each Aut(S_6)-orbit of pairs.
2. S_6 x S_6 has 469 such orbits, and 309 of them have exactly 1440 pairs. Since 4 * 1440 = 5760 > 5184, an approximate law fails on at most THREE of these 309.
3. Split the 309 orbits into four groups. An approximate law vanishes on all of at least one group.
4. Let w be reduced of length L >= 2 and write w = u v^-1 with |u| = floor(L/2), |v| = ceil(L/2). Then u and v are reduced, their last letters differ, and u(g,h) = v(g,h) for every pair in that group.
5. Swapping x and y, or inverting either, permutes S_6 x S_6 and preserves the number of failures. So we may assume w starts with x. This is the only symmetry reduction used.
6. For each group and each L = 2..37, search.cpp evaluates every such u and every reduced v on representatives of 64 orbits of the group, using an additive 64-bit fingerprint of the value vector. Equal values always give equal fingerprints, so no solution can be missed. Any match would be rechecked exactly on all 469 orbits. L = 1 is checked directly.

Result: no match and no approximate law for L = 1..37.

## Second program
indep6.cpp shares no code or data with search.cpp or gen.py and uses no symmetry reduction. It builds the outer automorphism separately, from the action of S_6 on its six synthematic totals, and checks that it is a bijective homomorphism that sends a transposition to a product of three. It picks four disjoint sets of 32 orbits of size 1440. By step 2, w vanishes on all of at least one set. If 1 <= |w| <= 37, then w = u v^-1 with u != v reduced, |u| <= 19, |v| <= 18, and u, v agree on that set. For each set it fingerprints all 774,840,977 reduced words of length <= 18 and all 1,549,681,956 of length 19, and finds no coincidence.

## Control
With the allowed failures for S_4 raised to 200, search.cpp (all first letters) gives the same number of solutions at each length 2..9 as brute_force_control.py, which tests every word on every pair (4, 12 and 60 at lengths 4, 6 and 8, none at the others). This tests the splitting in step 3.

## Relation to the S_5 claim (C-334)
The word is the same. S_6 contains S_5, so C-334 already implies that no EXACT law of S_6 is shorter than 38. What is new here is that no shorter word holds on 99% of pairs. That does not follow from the S_5 result, and the proof above does not use it.

## Reproduce
Put the attached files in one folder. Needs g++ (C++17), Python 3 and numpy; 2 cores, about 3 GB of memory.

    python3 run_all.py            # full check, about 60 minutes for part 1 and 45 for part 2
    python3 run_all.py --search   # part 1 only: word, control, main search
    python3 run_all.py --second   # part 2 only: second program
    python3 run_all.py --quick    # PARTIAL, about 5 minutes: main search for lengths <= 33, second program for <= 29

The script prints each result beside the expected one. search-log.txt is the output of part 1 from a clean folder. second-program-log.txt is the output of indep6.cpp for the four sets, run directly with the same arguments that run_all.py uses.

## Limits
- This covers S_6 and the 99% threshold only. It does not settle the problem for general n or for SL_n(2).
- The lower bound rests on computation, not a formal proof. Nobody outside this submission has reproduced it yet.

## Prior work
- Bulatov, Karpova, Shur, Startsev (arXiv:1609.03199) study the shortest POSITIVE identities u = v in S_5 and S_6, without inverses.
- Beker, Milicevic, Mrazovic (arXiv:2607.08557) give a lower bound for exact laws of S_n. Kozma and Thom (arXiv:1403.2324) give asymptotic upper bounds.
- We could not access the full text of Gimadeev and Vyalyi (2010, doi:10.1007/978-3-642-13182-0_14), which studies shortest identical relations in S_n. Its abstract mentions no exact small values.

Searches up to 2 January 2027 found no published value for S_6, exact or approximate. Papers were read with an automated reader, so something may have been missed. No claim of priority is made.
