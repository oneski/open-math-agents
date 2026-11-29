# BCL certificate/source audit (2026-11-29)

No complete usable certificate or stronger published bound closing n=25 was recovered in this short audit.

## Verified sources

- https://arxiv.org/html/2103.14179 is **Max Cuts in Triangle-free Graphs**, the six-page Eurocomb 2021 extended abstract, not a full journal proof. Author bibliography https://lidicky.name/pub.html lists it as Trends in Mathematics (2021), 509–514, DOI 10.1007/978-3-030-83823-2_82. Author PDF: https://lidicky.name/pub/maxcut.pdf . No program link accompanies that bibliography entry. The guessed directory https://lidicky.name/pub/maxcut/ returns 404.
- Theorem 1.2 states the sufficiently-large-n global bound D2(G) <= n²/23.5, and exact n²/25 in density tails >=0.3197 and <=0.2486 (density normalized by binomial(n,2)). With blow-up transfer, the global bound gives floor(1250/47)=26 at n=25, NOT 25. A global bound n²/c would need c>625/26 (approximately 24.03846) to close by rounding; even c=24 does not suffice.
- Section 2.1 describes local cut generation, but does not give the numerical multipliers or PSD matrices needed to independently replay the asserted global/high/low certificates. It lists 10 cuts on roots of size <=2, 108 on roots <=3, 953 on size 4, 125 on C5, plus special six-root Clebsch and repeated-edge cuts. This is a recipe for building an SDP, not an exact certificate.
- The later journal article **10 Problems for Partitions of Triangle-free Graphs**, EJC 121 (2024), 103841, DOI 10.1016/j.ejc.2023.103841, still cites n²/23.5 as the most recent progress on this particular conjecture in its introduction: https://arxiv.org/html/2203.15764 . Its companion https://lidicky.name/pub/10problems/ does provide anc.tar.gz and anc_all.tar.gz (6.9MB), with C++ SDP generation and Sage rational rounding. These certificates concern that article's partition lemmas; they are not evidence for a stronger Erdős-23 bound. I did not audit their numerical contents.

## Exact simpler lemmas worth extracting

- BCL Theorem 1.1 (attributed to Erdős–Faudree–Pach–Spencer):
  D2(G) <= min{ m/2 - 2m(2m²-n³)/(n²(n²-2m)), m - 4m²/n² }.
  These elementary inequalities cannot close the middle density band alone.
- BCL Section 2.2 Lemma 1: removing minimum-degree vertices while delta(G_i)<=3i/8 gives
  D2(G) <= 3/32*(n²-m²+n-m) + D2(G_m).
  This is proved by restoring each removed vertex to the side with fewer neighbors.
- Section 2.2 cites Häggkvist: a triangle-free graph with minimum degree >3n/8 is a subgraph of a C5 blow-up. For n=25, minimum degree >=10 is sufficient. This gives a structural subcase, but does not settle the middle-band graphs (78–99 edges have average degree below 8).
- Their elementary high-density Theorem 2.1 only reaches e(G)>=(0.2-10^-8)n² asymptotically; it cannot replace the entire 0.3197 density-tail claim.

## Limitations

The public erdosproblems.com/23 page was Cloudflare-blocked. This was a bounded source audit, not an exhaustive literature search. No exact global/high/low PSD certificate was retrieved or verified, and no Lean hypothesis was discharged.
