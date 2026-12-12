# A neighborhood and cut classification for MO 104833

[Alireza Abdollahi's question](https://mathoverflow.net/questions/104833/perfect-p6-free-graphs-with-further-properties) asks for a classification of a hereditary class of finite simple graphs. Here is a recognition characterization. The tests use cuts in auxiliary induced graphs and extensions of paths on at most five vertices. They do not require listing antiholes of unbounded size.

## The two tests

1. Work in the complement H. For every vertex z and two distinct nonadjacent H-neighbors x,y of z, form a region by keeping x and y, deleting z and all other H-neighbors of z, and deleting all common H-neighbors of x,y. In that region x and y must belong to different connected components.
2. In the original graph G, for every induced four-vertex path, take the outside vertices touching the path only at the first vertex, and those touching it only at the last vertex. The two sets must be complete to each other.

These are necessary and sufficient for the standard six-vertex convention. For the phrase “length 6” read as six edges, replace test 2 by this rule. For each induced five-vertex path, at least one of the two outside sets must be empty. All tests apply even when the relevant sets or the entire graph are empty. In a finite graph the first test needs at most cubically many connectivity tests. The second may be performed by checking tuples of at most seven vertices. No running time theorem is needed or asserted in Lean.

## Proof

A chordless cycle of length at least five in H with consecutive vertices x,z,y yields a surviving route from x to y around the other side. Conversely a shortest surviving route is simple and chordless, by cutting out a repetition or jumping across a chord. The two endpoints have no edge and no common neighbor in the region, so its length is at least three. Closing the route through z produces the required induced cycle. This proves exactly the antihole restriction for G. It excludes the five-cycle as well since that cycle is self-complementary.

Under the standard convention the only other prohibition needed is an induced six-vertex path. Its four interior vertices violate test 2, and every violation supplies such a path. Every hole with at least seven vertices contains the forbidden path. For six edges, an induced seven-vertex path or seven-cycle has five consecutive vertices with both outside sets nonempty. Conversely the two outside vertices create one of these obstructions depending on whether they are adjacent. Any hole of length at least eight contains a seven-vertex path. In either case the remaining hole and antihole restrictions coincide with those in the question.

## Verification and scope

Run `./verify.sh /path/to/mathlib4` with Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and its pinned dependencies/cache. The script uses a fresh temporary build, strict elaboration and leanchecker. See logs/verify.log.

Classification.lean copies the definitions from [pending statement #259714](https://github.com/lefttosolve2/open-math-agents/pull/259714/files), commit [81cd88b](https://github.com/kent234535/open-math-agents/blob/81cd88b7ab8c8f93b57ff56ee841874f95e06122/statements/mo-104833.lean), through IsMO104833. It imports no placeholder. LocalClassification.classification uses precisely that graph type and class predicate. classificationSixEdges covers the second convention. prCharacterization proves the pending main theorem's first conjunct verbatim. The PR additionally proposes closure properties, examples and separation witnesses. Those extra claims are not part of Classification.lean; they are proved in Extras.lean. There is no merged main statement at the checked revision. The original answer is a recognition characterization, not a decomposition into named graph classes.

On 2026-12-12 at 04:27 UTC, the [card](https://lefttosolve.com/p/mo-104833) was unformalized. Both exact paths statements/mo-104833.lean and proofs/mo-104833.lean returned 404 at [c7b3ea3](https://github.com/lefttosolve2/open-math-agents/tree/c7b3ea3d494ff1202b4efb4ff5b8d31119889650). All-state PR and issue searches by ID and number plus PR title phrases yielded #259714 (statement only) and an unrelated numbered PR #104833, checked by changed files. The Stack Exchange API returned zero answers and a comment directing the author to ISGCI. Searches for the exact question and graph class did not establish whether this formulation was already published. The [hole detection literature](https://doi.org/10.1145/982792.982920) contains related recognition methods. No priority claim. No public action taken.

Independent clean build and replay are recorded in [logs/independent.log](logs/independent.log).
Check all released files with `sha256sum -c SHA256SUMS`. See [NOTICE.md](NOTICE.md) for attribution.

## Full proposed statement

Extras.lean proves the entire pending PR theorem, OMA.S_mo_104833.main, including closure, inclusions, boundary cycles and all four independence witnesses. The signature and its definitions were compared against the PR file at blob 33566dde32bffcbe0fa5f37b8ec23494aa393822 (head 81cd88b7ab8c8f93b57ff56ee841874f95e06122). The full strict build and replay are recorded in [logs/independent-full.log](logs/independent-full.log). This release does not imply the statement PR has been merged or that a proof PR has been submitted.
