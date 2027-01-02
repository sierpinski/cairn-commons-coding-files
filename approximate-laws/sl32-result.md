# Shortest 99% approximate law of SL_3(2) has length 34

Capital letters are inverses and [a,b] = a b a^-1 b^-1. G = SL_3(2) has order 168, so G x G has 28224 pairs and an
approximate law may fail (w(g,h) != 1) on at most 282 of them.

## Upper bound (by hand)
Let z = y^-1 x y and W = [z^4, x^3] [x^-4, z^-3]. Then W = y^-1 w y with the cyclically reduced word of length 34

    w = xxxx y xxx Y XXXX y XXXXXXX Y XXX y xxxx Y xxx     (4+1+3+1+4+1+7+1+3+1+4+1+3 = 34)

x and z are conjugate, so they have the same order, and element orders in SL_3(2) are 1, 2, 3, 4, 7.
- Order dividing 3: x^3 = z^-3 = 1, so both commutators are trivial.
- Order dividing 4: z^4 = x^-4 = 1, so both commutators are trivial.
- Order dividing 7: x^-4 = x^3 and z^-3 = z^4, so W = [z^4, x^3] [x^3, z^4] = 1.

So w is an exact law: it holds on all 28224 pairs.

## Lower bound: nothing of length <= 33
1. If f is an automorphism of G, then w(f(g), f(h)) = f(w(g,h)). So w fails on all or none of each Aut(G)-orbit of pairs.
2. G has at least 336 automorphisms: 168 inner ones (the centre is trivial), and their products with A -> (A^T)^-1. That map is not
   inner, because it exchanges the characteristic polynomials t^3+t+1 and t^3+t^2+1 of the elements of order 7.
3. An automorphism that fixes a generating pair is the identity. So each orbit of generating pairs has at least 336 > 282 members.
   An approximate law therefore vanishes on EVERY generating pair.
4. Let w be reduced of length L >= 2 and write w = u v^-1 with |u| = floor(L/2), |v| = ceil(L/2). Then u and v are reduced,
   their last letters differ, and u(g,h) = v(g,h) for every generating pair.
5. Swapping x and y, or inverting either, permutes G x G and preserves the number of failures. So we may assume w starts with x.
   This is the only symmetry reduction used.
6. For each L = 2..33, search.cpp evaluates every such u and every reduced v on representatives of 64 orbits of size 336,
   using an additive 64-bit fingerprint of the value vector. Equal values always give equal fingerprints, so no solution can be missed.
   Any match is rechecked exactly on all orbits. L = 1 is checked directly.

Result: no approximate law for L = 1..33. At L = 34 the same program finds 136 words starting with x, including w, and every
one of them holds on all pairs.

## Second program (indep_sl32.cpp)
Shares no code or data with search.cpp and uses no symmetry reduction. It evaluates every reduced word of length <= 17 on 40
generating pairs, as 3x3 matrices over F_2. If 1 <= |w| <= 33, then w = u v^-1 with u != v reduced, |u| <= 17, |v| <= 16, and u, v
agree on those pairs by step 3. All 86,093,441 words of length <= 16 and 172,186,884 of length 17 are fingerprinted, and there is no
coincidence within the first set or between the two.

## Control
For S_4 with its true limit (5 failures), search.cpp with all first letters gives the same number of solutions at each length
2..12 as brute_force_control.py, which tests every word on every pair. This uses the same must-vanish branch of the program.

## Scope
SL_3(2) and the 99% threshold only. The problem page asks whether SL_n(2) has an approximate law of length at most 10n: for n = 3 it does
not, since 34 > 30. This says nothing about other n. The lower bound rests on computation, not a formal proof.
