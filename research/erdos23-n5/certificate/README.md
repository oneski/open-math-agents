# Corrected coefficient replay for Erdős 23 on 25 vertices

The published primal vector passes the target with newly selected, correctly normalized rules at both root sizes. The full corrected dual bound remains unknown. The arXiv package supplies the dual multipliers indexed by row number but omits the frozen 6,359-row table. The author’s generator uses unseeded random restarts. A search of the public repository history, releases and arXiv ancillary archive did not recover that table. Applying its old multipliers to newly generated rows would require an explicit match.

## Exact numerical results

The test vector uses the first 12,172 coordinates of the published primal x, rounded to integers on a 10¹² scale, clipped at zero and divided by their sum (1,000,000,000,051). The state order is the standard output of nauty 2.8.9 geng -t 10, the version and flags specified by the producer. The source archive does not contain a separate frozen state list. Its edge density under this reconstruction is 0.2794692.

The seven-root rules achieve 778922735095801/9450000000481950 ≈ 0.082425686. The eight-root rules achieve 40933642567313/900000000045900 ≈ 0.045481825. Both are below 52/625 = 0.0832. The independent VF2 replay recovered both fractions exactly. The rules are feasible choices, and their optimality is unnecessary for these upper bounds. [Rules and exact scores](state-result.json)

There is also an exact obstruction to using just these two fixed collections and the density band. Among all distributions on the 12,172 order-ten states with density between 156/625 and 198/625, the largest possible value of the smaller collection score is 96613/365625 ≈ 0.264240684. A three-state distribution attains it. A weighted combination with coefficients 4/5 and 1/5 is bounded statewise by 22/585 plus 93/130 times edge density. The witness can violate other necessary graph constraints. [Matching lower and upper witnesses](portfolio-result.json)

Additional experiments tested 19 complete bipartite and 2,964 five-cycle blow-up part-size patterns with isolated vertices in the middle band. The two-collection test selected the better collection for each pattern. [Finite graph diagnostics](graph-result.json)

## Replay

Build geng from nauty 2.8.9 and put it on PATH. Use a little-endian machine with a C++17 compiler and Python. Tested package versions are numpy 2.4.6, scipy 1.17.1, igraph 1.0.0, sympy 1.14.0 and threadpoolctl 3.8.0. Run from this directory.

```sh
mkdir -p work
curl -fsSL https://arxiv.org/src/2606.28041v1 -o work/source.tar
for n in 6 7 8 9 10; do geng -qt "$n" > "work/g$n"; done
c++ -O3 -std=c++17 root_rows.cpp -o work/root_rows
for k in 6 7 8; do work/root_rows "$k" "work/g$k" "work/g$((k+2))" "work/rows$k"; done
python independent_replay.py work work/source.tar state-result.json
python check_portfolio.py work state-result.json work/portfolio.json
```

The independent replay uses graph6 input and the saved rules and does not read the C++ tables. To regenerate the rule selections run `python check_state.py work work/source.tar work/state.json`. The C++ tables satisfy the integer root-mass and edge-total identities for each checked state. The arXiv archive SHA-256 is 15e49186a7bf2496abfc9617817269db6adf28d48c25850f54982096a8d474cf.

## Search checkpoint

The universal search allows additional conditional cut and moment inequalities. No exact all-state contradiction was obtained. The saved pools are restart data. Decompress pool7.json.gz or active8.json.gz, then pass that JSON path as the third argument to search_bound.py (k=7) or active_search.py (k=8). Only a strictly negative integer combination on every column closes the search. Even such a certificate would still need its combinatorial coverage and arithmetic replay checked in Lean.
