# Sharp slow-coloring bounds from a proper coloring

[Read the paper](paper/Triples.pdf) · [TeX](paper/Triples.tex) · [Lean targets](Triples.lean) · [Formalization record](formalization.yaml)

How many points can Lister score on a graph with a given order and a known proper coloring? This project proves an exact formula for complete multipartite graphs with parts of size at most three. The formula bounds the score for any coloring, even if some classes have more than three vertices.

For $h \le n \le 3h$ the maximum over all $h$-colorable graphs on $n$ vertices is

$$
T_{\lfloor (n+h)/2 \rfloor} + ((n+h)\bmod 2) + [ (n,h)\in E ],
$$

where $T_i=i(i+1)/2$ and $E$ consists of $(5,2),(8,3),(11,4),(14,5),(6,3),(9,4),(10,5)$. Every maximum is attained by a complete multipartite graph. The upper bound holds for larger orders as well.

With $h=k+1$ the proposed upper bound $(h+1)n/2$ in [Ireland's Question 7.1](https://hexagonmath.org/2612.07336) holds for $k$-trees in the following ranges.

* $n=h+2a$ with $a\ge 3$ and $h\ge T_a$.
* $n=h+2a+1$ with $h\ge\max(6,a(a-1)+1)$.

The first follows from a stronger deficit bound for graphs without induced four-cycles. The second holds for every graph having the given coloring. The general k-tree question remains open in this work.

## Reproduce the checks

Use [elan](https://github.com/leanprover/elan) with Lean 4.35.0. The manifest pins Mathlib and its dependencies.

~~~sh
lake exe cache get
lake build
lake env leanchecker Triples
python verify.py
~~~

The root file audits all fifteen target theorems. They use only the standard axioms of propositional extensionality, classical choice and quotient soundness. The solution imports no challenge file. [Challenge.lean](Challenge.lean) contains fifteen deliberate placeholders in an independent statement file for [comparator.json](comparator.json). No external verification or registration is implied.

| Result | Module | Declaration in Triples |
|---|---|---|
| Unique game value | [Value](Triples/Value.lean) | `exists_score` |
| Max-min recurrence | [Value](Triples/Value.lean) | `recurrence` |
| Theorem 1, correction formula | [Formula](Triples/Formula.lean) | `closed_form` |
| Theorem 1, cutoff | [Projection](Triples/Projection.lean) | `correction_zero` |
| Theorem 1, upper bound | [Score](Triples/Score.lean) | `coloring_bound` |
| Theorem 1, exact value | [Extremal](Triples/Extremal.lean) | `exact_score` |
| Theorem 1, compression | [Sharp](Triples/Sharp.lean) | `compression` |
| Theorem 2, upper bound | [Extremal](Triples/Extremal.lean) | `order_bound` |
| Theorem 2, sharpness | [Sharp](Triples/Sharp.lean) | `sharp` |
| Lemma on adding one vertex | [Cone](Triples/Cone.lean) | `add_vertex` |
| Theorem 3, even deficit | [Dense](Triples/Dense.lean) | `even_deficit` |
| Theorem 3, even range | [Dense](Triples/Dense.lean) | `even_range` |
| Theorem 3, odd range | [Dense](Triples/Dense.lean) | `odd_range` |
| Corollary for k-trees, even range | [Trees](Triples/Trees.lean) | `tree_even` |
| Corollary for k-trees, odd range | [Trees](Triples/Trees.lean) | `tree_odd` |

Win counts total points. The integers P, cap and tr in the sources represent twice the displayed potential, upper bound and triangular number respectively. The integer correction F uses the same scale as in the paper. The graph constructed by sharp is a finite set of ordered pairs with adjacency given by distinct first coordinates.

The Python program requires only the standard library (Python 3.10 or later). It computes scores by optimizing the continuation threshold independently of the formula and checks 28,628 integer partitions through order 30, including the 330 maxima in the stated range. It also checks 12,340 profiles with at most 40 parts of sizes one through three and compares with every legal mark vector and reply size through order 10. No numerical experiment is needed by the proof.

## Provenance and licenses

Manas Agarwal directed this research. OpenAI Codex (GPT-6) chose the questions, searched the literature, developed the arguments, wrote the code and formal proofs and drafted the manuscript. This is a preprint without peer review.

The game and coloring definitions draw on [Slow coloring of complete bipartite graphs with one fixed part](https://github.com/lostden/slow-coloring-bipartite/tree/v1.0.0) and [A sharp threshold for minimum slow coloring of k-trees](https://github.com/lostden/slow-coloring-clique-threshold/tree/v1.0.0). This project works with total scores, and its k-tree argument also excludes induced four-cycles.

The code is licensed under [Apache 2.0](LICENSE). The paper and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
