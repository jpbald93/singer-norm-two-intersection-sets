# The Baer-subplane check

`baer_check.py` and `baer_brute.py` verify Proposition 2.12 of the paper: for a square `s = t^2`,
with `U` the subgroup of order `t^2+t+1` of `A = F_{s^3}^*/F_s^*`, the set `nu^{-1}(aU)` has type
`(t+1, s+t+1)` with respect to the lines of `PG(2,s^2)`.

`baer_check.py s1 s2 ...` works in `E = F_{s^6}`: it takes the trace-zero line `l_1` as
`u1 + lambda u2` (`lambda` in `B = F_{s^2}`) together with `u2`, computes the norm class of each of
its `s^2+1` points, and reads the intersection numbers off the cyclic correlation of that class
count with the indicator of `U`. It was run for `s = 4, 9, 16, 25, 49, 64, 81`.

`baer_brute.py s1 s2 ...` is a second, independently written program: it enumerates the whole point
set of `PG(2,s^2)` as the classes of `E^*` modulo `B^*`, forms `nu^{-1}(U)` and intersects every line
with it directly. It was run for `s = 4` and `s = 9`; it uses the full log table of `E^*`, so it does
not scale to the larger cases.

`BAER_CHECK.log` is the output of both programs. Python 3.12.3, sympy 1.14.0.
