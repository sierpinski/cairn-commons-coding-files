# Shortest 99% approximate law of S_5 has length 38

Notation: F_2 = <x,y>, capital letters are inverses, [a,b] = a b a^-1 b^-1. |S_5 x S_5| = 14400, so an
approximate law may fail (w(g,h) != 1) on at most 144 pairs.

## Upper bound (by hand)
Let z = y^-1 x y and W = [x^5, z^-12], a word of reduced length 38:

    xxxxx Y XXXXXXXXXXXX y XXXXX Y xxxxxxxxxxxx y     (5+1+12+1+5+1+12+1 = 38)

Every element of S_5 has order 1,2,3,4,5 or 6, so its order divides 5 or 12. x and z are conjugate, so they
have the same order: if it divides 5 then x^5 = 1, if it divides 12 then z^12 = 1. Either way W = 1 on every pair.
So W is an exact law. (check38.py tests a cyclic rotation of W on all 14400 pairs.)

## Lower bound (no approximate law of length <= 37)
1. w(k^-1 g k, k^-1 h k) = k^-1 w(g,h) k, so w fails on all or none of each conjugacy class of pairs.
2. S_5 x S_5 has 161 classes of pairs; 104 of them have exactly 120 pairs. Since 2*120 = 240 > 144, an approximate
   law fails on at most ONE of these 104 classes.
3. Split the 104 classes into two halves of 52. An approximate law vanishes on all of at least one half.
4. Let w be reduced of length L >= 2. Write w = u v^-1 with |u| = floor(L/2), |v| = ceil(L/2). Then u and v are reduced,
   their last letters differ, and u(g,h) = v(g,h) for every pair in that half.
5. Swapping x and y, or inverting either, permutes S_5 x S_5 and so preserves the number of failures. So we may assume
   w starts with x. This is the only symmetry reduction used.
6. search.cpp evaluates, for each half and each L = 2..37, every such u and every reduced v on the 52 class
   representatives, using an additive 64-bit fingerprint of the value vector. Equal values always give equal fingerprints, so no
   solution can be missed; any fingerprint match is rechecked exactly on all 161 classes. L = 1 is checked directly.
   Result: no match at all for L = 27..37, and no approximate law for any L = 1..37.

## Second program (indep5.cpp)
Shares no code or data with search.cpp and uses no symmetry reduction. It picks two disjoint sets of 32 classes of size 120;
by step 2, w vanishes on all of one set. If 1 <= |w| <= 37, then w = u v^-1 with u != v reduced, |u| <= 19, |v| <= 18, and u, v
agree on that set. The program fingerprints all 774,840,977 reduced words of length <= 18 and all 1,549,681,956 of length 19
and finds no coincidence, for both sets.

Disclosure: the first run (pair seed 2027, no separate hash seed) reported ONE coincidence in set 0, between lengths 19 and
<= 18. About 0.065 accidental 64-bit coincidences are expected per set. Set 0 was rerun on the same 32 pairs with new fingerprint constants
(hash seed 777): none. Equal values would coincide under any constants, so the clean run is conclusive. run_all.py
uses the hash seed 777 for both sets.

## Control for the class-splitting logic
run_all.py raises the allowed failures for S_4 to 60, 120 and 200 and compares the number of solutions of
each length 2..9 from search.cpp (all first letters) with brute_force_control.py, which tests every word on every pair.
The counts agree. Only the 200 setting has solutions in that range (4, 12 and 60 at lengths 4, 6 and 8), so it is the informative one.

## Scope
S_5 and the 99% threshold only. Floating-point arithmetic is not used in the decisions. The result rests on computation, not a formal proof.
