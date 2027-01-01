# f(2,2,3) >= 15

f(2,2,3) is the least f such that every f points in the plane split into A and B with every union of two convex
sets containing A meeting every union of three convex sets containing B.

**Result.** Neither of these 14-point sets has such a partition, so f(2,2,3) >= 15.

P1 = (743577,882041) (148285,400892) (441397,533483) (393853,531606) (660309,743725) (792066,78591) (519976,529412) (72739,356179) (640156,420310) (995871,64676) (709286,844910) (775381,359082) (833040,978852) (635096,512743)

P2 = (286027,317540) (541026,485296) (24332,915871) (451453,458299) (340069,433351) (392797,462845) (858623,349089) (249254,641952) (258724,44900) (485405,507016) (93045,792602) (265844,151082) (141139,721288) (896547,558238)

**Check.** For each of the 16384 ordered partitions A|B, verify_witness.py finds covers of A by at most two hulls and
B by at most three hulls that are pairwise disjoint across the two sides, using integer arithmetic only. P1 and P2 both pass.
The search program that found them shares no code with the checker.

    python3 verify_witness.py 2 3 743577,882041 148285,400892 441397,533483 393853,531606 660309,743725 792066,78591 519976,529412 72739,356179 640156,420310 995871,64676 709286,844910 775381,359082 833040,978852 635096,512743
    python3 verify_witness.py 2 3 286027,317540 541026,485296 24332,915871 451453,458299 340069,433351 392797,462845 858623,349089 249254,641952 258724,44900 485405,507016 93045,792602 265844,151082 141139,721288 896547,558238

**How they were found.** Simulated annealing on integer coordinates, minimising the number of partitions without
disjoint covers.

**Not claimed.** No upper bound. About 80 CPU-minutes of searching at 15 points, started from P1 and P2, found
no example; the best attempt left 26 of 32768 partitions uncovered. This is weak evidence only.
