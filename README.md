# Counterexample to Schauz's On-line List Edge Coloring Conjecture (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization disproving Uwe Schauz's **On-line List Edge Coloring Conjecture** ([*European J. Oper. Res.* 254 (2016) 746–754](https://doi.org/10.1016/j.ejor.2016.04.056); [`arXiv:1509.00488`](https://arxiv.org/abs/1509.00488)), which asserts that the edge-paintability index (on-line list chromatic index) $\chi'_P(G)$ equals the chromatic index $\chi'(G)$ for every finite loopless multigraph $G$.

Let $G_8$ be the 8-vertex cubic simple graph obtained from $K_{3,3}$ by truncating one vertex (replacing it by a triangle). Directly over Mathlib's `SimpleGraph`, `SimpleGraph.lineGraph`, `SimpleGraph.chromaticNumber`, and `combinatorial_nullstellensatz_exists_eval_nonzero`, the two Palomar Comparator-checked headline theorems in [`Challenge.lean`](Challenge.lean) establish:

1. **Refutation of Schauz's On-line List Edge Coloring Conjecture (`OnlineListEdgeColouring.not_onlineListEdgeColouringConjecture`):**
   $\neg \text{OnlineListEdgeColouringConjecture}$ — the conjecture fails already on finite simple cubic graphs (and hence on finite loopless multigraphs).
2. **Exact Separation on $G_8$ (`OnlineListEdgeColouring.G8_separation`):**
   $$G_8 \text{ is } 3\text{-regular}, \qquad \chi'(G_8) = \chi'_\ell(G_8) = 3 < 4 = \chi'_P(G_8).$$
   In particular, the line graph $L(G_8)$ strictly separates on-line choosability (paintability) from ordinary list choosability and chromatic index.

Every proof is verified by the Lean 4.35.0 kernel with zero `sorry` outside [`Challenge.lean`](Challenge.lean), zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical context and exact scope boundary

- **Background:**
  The classical List Edge Coloring Conjecture (LECC) asserts $\chi'_\ell(G) = \chi'(G)$ for every loopless multigraph $G$. It is proved for bipartite multigraphs by Galvin ([*J. Combin. Theory Ser. B* 63, 1995](https://doi.org/10.1006/jctb.1995.1011)), asymptotically $\chi'_\ell(G) \le (1+o(1))\Delta(G)$ for simple graphs by Kahn ([*J. Combin. Theory Ser. A* 73, 1996](https://doi.org/10.1006/jcta.1996.0001)), and for planar regular class 1 multigraphs by Ellingham and Goddyn ([*Combinatorica* 16, 1996](https://doi.org/10.1007/bf01261320)) via the Alon–Tarsi method ([*Combinatorica* 12, 1992](https://doi.org/10.1007/bf01204715)).
  The on-line list colouring (paintability) game was introduced independently by Schauz ([*Electron. J. Combin.* 16, 2009](https://doi.org/10.37236/166)) and Zhu ([*Electron. J. Combin.* 16, 2009](https://doi.org/10.37236/216)). Schauz's paintability Combinatorial Nullstellensatz ([*Electron. J. Combin.* 17, 2010](https://doi.org/10.37236/448)) upgrades every nonzero Alon–Tarsi coefficient to an on-line bound, so any counterexample to $\chi'_P(G) = \chi'(G)$ must have vanishing signed one-factorization sum. In [*J. Discrete Algorithms* 52–53, 2018](https://doi.org/10.1016/j.jda.2018.11.014) ([`arXiv:1705.00484`](https://arxiv.org/abs/1705.00484), §4.1), Schauz identified $G_8$ among the small regular graphs on 8 vertices with zero signed sum left undecided by the Alon–Tarsi test.
  Offline 3-edge-choosability of $G_8$ (and all 3-regular graphs on at most 8 vertices) was previously established in Eliška Vítková's Charles University bachelor's thesis, *Experimentální ověření hypotézy o hranové vybíravosti* (*Experimental evaluation of the edge choosability conjecture*, Faculty of Mathematics and Physics, Computer Science Institute of Charles University, advisor Zdeněk Dvořák, referee Vít Jelínek, defended 9 September 2026; Charles University Digital Repository handle [`hdl:20.500.11956/213325`](https://hdl.handle.net/20.500.11956/213325), NUŠL [`nusl-782718`](https://www.nusl.cz/ntk/nusl-782718), OpenAlex [`W7220626995`](https://openalex.org/W7220626995)), using Dvořák's strengthening of the Alon–Tarsi method ([`arXiv:2301.06571`](https://arxiv.org/abs/2301.06571)) with Picat CP/SAT solvers and brute-force verification. (Verification note: on 2026-12-06, the Handle System resolution, NUŠL MARCXML/OAI-PMH metadata record, and OpenAlex record—including titles, author, advisor, referee, institution, defense date, and official Czech/English abstracts—were independently verified live; the thesis PDF full text itself is marked `restrictedAccess` in NUŠL and direct HTTP requests to `dspace.cuni.cz` timed out on that date, so attribution rests strictly on the live-verified repository metadata and abstracts, which address only the offline conjecture.)
- **What is proved unconditionally in Lean:**
  This repository proves unconditionally in Lean 4 that $G_8$ is 3-regular with $\chi'(G_8) = 3$, $\chi'_\ell(G_8) = 3$, and $\chi'_P(G_8) = 4$, independently reproving the offline bound $\chi'_\ell(G_8) = 3$ via 64 kernel-checked Combinatorial Nullstellensatz witnesses and establishing the online separation $\chi'_P(G_8) = 4$ that refutes Schauz's On-line List Edge Coloring Conjecture (`arXiv:1509.00488`).
- **Prior-art search scope and originality disclosure (2026-12-06):**
  To check whether an earlier counterexample to Schauz's On-line List Edge Coloring Conjecture or a prior line graph with $\chi'_P(G) > \chi'_\ell(G)$ had been published or posted, a structured 12-venue search was run on `2026-12-06T01:33:03Z` UTC (up to 5 results per query per venue, excluding this repository; all 12 venues returned `ok`) across: `google-deepmind/formal-conjectures` PRs/issues, GitHub-wide issues/PRs, GitHub public repositories, GitHub code search, the Palomar Registry API (`data.palomar-registry.org`), `lefttosolve2/open-math-agents`, arXiv (`export.arxiv.org`), OpenAlex (`api.openalex.org`), Hexagon Math (`hexagonmath.org`), Zenodo (`zenodo.org`), `isitsolved.com`, and five watched public AI-math/Lean repositories (`kolinhuang0427/open-math-results`, `kolinhuang0427/open-conjectures`, `LuminaBench/solved-conjectures`, `openai/math`, `jaakkokulhia/game-theory-pack`). Every venue was queried with the seven exact strings `"On-line List Edge Coloring Conjecture"`, `"online list edge coloring conjecture"`, `"edge paintability counterexample"`, `"paintability line graph counterexample"`, `"edge-paintable cubic graph"`, `"G8 paintability"`, and `"truncated K_{3,3} paintability"`. In addition, on `2026-12-06` we audited all OpenAlex forward citations of Schauz (2016, `10.1016/j.ejor.2016.04.056`, 6 citing works), Schauz (2018, `10.1016/j.jda.2018.11.014`, 5 citing works), and Dvořák (2023, `arXiv:2301.06571`, 2 indexed citing works), and ran broader arXiv and OpenAlex phrase searches (`"edge-paintability"`, `"edge paintability"`, `"paintability" AND "line graph"`, `"on-line list edge" OR "online list edge"`). Aside from Schauz's original 2016 conjecture paper (`arXiv:1509.00488`), all returned items were unrelated lexical matches, sports-timetabling applications, unrelated online-algorithm edge-colouring papers, or positive partial results; no prior counterexample to $\chi'_P(G) = \chi'(G)$ and no prior line-graph separation $\chi'_P(G) > \chi'_\ell(G)$ was found. Zero hits across these queried surfaces do not prove absolute priority: unpublished work, conference talks, paywalled or non-English literature not indexed by these APIs, or results phrased in different terminology outside the searched venues were not checked, so priority outside the searched venues remains unknown.
- **What remains open:**
  The offline List Edge Coloring Conjecture ($\chi'_\ell(G) = \chi'(G)$) remains open in general and is not claimed to be settled here. Supporting results in `Game.lean` (`IsPaintable.isChoosable`, `paintable_of_kernels`) are classical background (Schauz 2009; Zhu 2009) used to structure the proofs and are not claimed as novel.

## The counterexample $G_8$

On vertex set $\mathrm{Fin}\ 8$ with vertices $u_1, u_2, w_1, w_2, w_3, t_1, t_2, t_3 = 0, \dots, 7$, the 12 edges of $G_8$ are:

$$u_1 w_1,\ u_1 w_2,\ u_1 w_3,\ u_2 w_1,\ u_2 w_2,\ u_2 w_3,\ w_1 t_1,\ w_2 t_2,\ w_3 t_3,\ t_1 t_2,\ t_2 t_3,\ t_1 t_3.$$

Contracting the triangle $t_1 t_2 t_3$ recovers $K_{3,3}$. $G_8$ is cubic, non-bipartite, and non-planar, and admits an explicit proper 3-edge-colouring.

## Proof architecture

All proofs work on `lineG8`, an explicit copy of `G8.lineGraph` on `Fin 12`, and transfer along the graph isomorphism `lineIso : lineG8 ≃g G8.lineGraph`:

1. **Chromatic index $\chi'(G_8) = 3$ (`LineGraph.lean`):**
   Verifies `G8_isRegularOfDegree`, constructs the graph isomorphism `lineIso`, exhibits an explicit proper 3-colouring of `lineG8`, and shows 2 colours are impossible on a 3-edge vertex star.
2. **Not edge 3-paintable: $\chi'_P(G_8) \ge 4$ (`Lister.lean`, `ListerCertificate.lean`):**
   `Lister.lean` proves `not_paintable_of_check` by strong induction on total remaining tokens: any list of game positions passing `checkEntry` (supporting both marking moves `mark = true` checked across all independent subsets via `forallIndep_sound`, and monotone subposition restrictions `mark = false`) certifies a winning strategy for Lister. `ListerCertificate.lean` supplies a 271-position strategy checked in the Lean kernel by `decide +kernel`, yielding `not_isPaintable_lineG8_three`.
3. **Edge 4-paintable: $\chi'_P(G_8) \le 4$ (`Game.lean`, `KernelOrientation.lean`):**
   `Game.lean` proves the on-line Bondy–Boppana–Siegel kernel lemma (`paintable_of_kernels`). `KernelOrientation.lean` gives an explicit orientation `g8Arc` of `lineG8` with out-degrees at most 3 and a table `g8Kernels` of kernels for all $2^{12} = 4{,}096$ vertex subsets checked in the Lean kernel by `decide +kernel`, yielding `isPaintable_lineG8_four`.
4. **3-edge-choosable: $\chi'_\ell(G_8) = 3$ (`Nullstellensatz.lean`, `Choosability.lean`):**
   `Nullstellensatz.lean` connects the computable recursive expansion `coeffRec` to Mathlib's `combinatorial_nullstellensatz_exists_eval_nonzero` (`exists_ne_of_coeffRec`). Following a Dvořák-style colour-class reduction, `Choosability.lean` certifies 64 witnesses `(I, d, cap)` via `decide +kernel` ruling out all nonempty colour classes outside 10 admissible sets (`g8Classes_cover`), solves the resulting 12 linear multiplicity equations into 6 cases (`exists_pattern`), and supplies an explicit proper colouring for every case (`isChoosable_lineG8_three`).

## Repository layout

| File | Role |
|---|---|
| [`Challenge.lean`](Challenge.lean) | Minimal Mathlib-only definitions (`IsChoosable`, `listChromaticNumber`, `Paintable`, `IsPaintable`, `paintNumber`, `chromaticIndex`, `IsEdgeChoosable`, `listChromaticIndex`, `IsEdgePaintable`, `paintChromaticIndex`, `OnlineListEdgeColouringConjecture`, `g8Edges`, `G8`) and the two compared headline theorems |
| [`Solution.lean`](Solution.lean) | Solution root importing `OnlineListEdgeColouring` for Palomar Comparator |
| [`OnlineListEdgeColouring/ChallengeDefs.lean`](OnlineListEdgeColouring/ChallengeDefs.lean) | Byte-identical header and shared core definitions mirroring `Challenge.lean` |
| [`OnlineListEdgeColouring/Masks.lean`](OnlineListEdgeColouring/Masks.lean) | Bitmask bijection `ofMask` and kernel loop helper `allBelow` |
| [`OnlineListEdgeColouring/Game.lean`](OnlineListEdgeColouring/Game.lean) | Paint-game monotonicity, isomorphism transfer, `paintable_iff`, `IsPaintable.isChoosable`, and `paintable_of_kernels` |
| [`OnlineListEdgeColouring/LineGraph.lean`](OnlineListEdgeColouring/LineGraph.lean) | Explicit `lineG8` on `Fin 12`, isomorphism `lineIso`, 3-regularity, and `chromaticIndex_G8` |
| [`OnlineListEdgeColouring/Lister.lean`](OnlineListEdgeColouring/Lister.lean) | Soundness of the Lister winning-strategy checker (`not_paintable_of_check`) |
| [`OnlineListEdgeColouring/ListerCertificate.lean`](OnlineListEdgeColouring/ListerCertificate.lean) | 271-position Lister winning strategy certified by `decide +kernel` (`not_isPaintable_lineG8_three`) |
| [`OnlineListEdgeColouring/Nullstellensatz.lean`](OnlineListEdgeColouring/Nullstellensatz.lean) | Computable graph-polynomial coefficient `coeffRec` and Alon–Tarsi lemma via Mathlib's Combinatorial Nullstellensatz |
| [`OnlineListEdgeColouring/Choosability.lean`](OnlineListEdgeColouring/Choosability.lean) | 64-witness colour-class reduction, 10 admissible classes, and 6 pattern colourings (`isChoosable_lineG8_three`) |
| [`OnlineListEdgeColouring/KernelOrientation.lean`](OnlineListEdgeColouring/KernelOrientation.lean) | Out-degree-$\le 3$ orientation of `lineG8` with kernel table across all 4,096 subsets (`isPaintable_lineG8_four`) |
| [`OnlineListEdgeColouring/Main.lean`](OnlineListEdgeColouring/Main.lean) | Public proofs of `not_onlineListEdgeColouringConjecture` and `G8_separation` |
| [`comparator.json`](comparator.json) | Palomar Comparator configuration |
| [`formalization.yaml`](formalization.yaml) | Structured formalization metadata (v0.4) |

## Verification

Build the full library and run Palomar Comparator locally (requires Lean `v4.35.0` and `bwrap`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
