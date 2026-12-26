# Checking the proof

**Giovanni Viglietta** · [Research announcement](README.md) · [Geometric model](MODEL.md)

## Uninterrupted motions

In [Results.lean](Results.lean), `theorem_one_exact`, `theorem_two_exact` and `theorem_three_exact` use the number of interruptions in a schedule. The theorem [`admission_exact`](Results.lean#L169) proves that a schedule with no interruptions exists if and only if a schedule of full turns exists. This holds for both contact rules, including when the number of moves is bounded. See [ZeroLists.lean](Proof/ZeroLists.lean) and [OnceStops.lean](Proof/OnceStops.lean).

## Main results

| Statement | Lean declaration |
| --- | --- |
| Theorem 1. A net of a 71-face convex polyhedron requires exactly one interruption. | [`theorem_one_exact`](Results.lean#L207) |
| Theorem 2. NP-hardness of opening every hinge exactly once, with integer vertex coordinates and either contact rule. | [`theorem_two_exact`](Results.lean#L222) |
| Theorem 3. PSPACE-completeness for rational and integer vertex coordinates, under either contact rule. | [`theorem_three_exact`](Results.lean#L228) |
| For every net produced by the reduction in Theorem 3, every shortest sequential blooming has one interruption. | [`extra_moves_hard`](Results.lean#L257) |
| The two 71-face polyhedra have the same incidences and cuts but give different answers. | [`companion_71_exact`](Results.lean#L320) |
| The family with $38r+33$ faces and $76r+62$ vertices. | [`companion_family_exact`](Results.lean#L313) |
| Both hardness results with 3 faces per vertex, 7 leaves in the hinge tree and 6 in the cut tree. | [Bounds](Results.lean#L78) · [Once per hinge](Results.lean#L283) · [Repeated turns](Results.lean#L275) |
| Conversion to integer vertex coordinates takes polynomial time. | [GridMachine.lean](Constructions/Blooming/GridMachine.lean) · `grid_machine` and `supplied_machine` |
| Parametrizing each turn by its physical angle gives the same answer. | [Angles.lean](Proof/Angles.lean) · `same_turn` and `same_answer` |

The [move count](Proof/MotionResults.lean#L13-L33) records a stop at an intermediate angle only if another hinge moves next. The [optimality statement](Proof/MotionResults.lean#L167-L170) quantifies over all sequential bloomings. In Theorem 3, for $H$ hinges the blooming produced by the reduction takes $H+1$ moves, and every uninterrupted one requires at least $H+2$ moves. The lower bounds allow contact at face boundaries. The motion supplied by the reduction satisfies the no-recontact rule.

The hinge tree has one node for each face. The cut tree has one node for each vertex of the polyhedron. [LeafProfile.lean](Foundations/Bloom/LeafProfile.lean) identifies the leaves of the cut tree by counting vertices with exactly one neighbor along a cut edge. Both reductions give a hinge tree with exactly 3 branching nodes. The [tree description](Foundations/Bloom/PatternLeaves.lean) shows how to obtain it by lengthening a single chain.

## Contributions and sources

| Part | Description |
| --- | --- |
| [Original contributions](Results.lean) | We give a 71-face convex polyhedron whose prescribed net requires exactly one interruption. For uninterrupted sequential bloomings, we prove NP-hardness when each hinge opens once and PSPACE-completeness when repeated turns are allowed. |
| Shared work | The PSPACE reduction uses the [constraint-logic construction](Bridge/SourceHardness.lean) from [net reconfiguration](https://github.com/viglietta/net-reconfiguration). The two proofs also share arithmetic and sign tests. |
| Adapted proofs | Three [modules in Bridge](licenses/README.md#adapted-proofs) adapt Robert D. Barish’s proofs of stack-machine simulation. |
| Bundled libraries | The [Vendor](Vendor/) directory contains the required parts of Robert D. Barish’s formalization, Mathlib and its supporting libraries. See [sources and licenses](licenses/README.md). |

[Foundations](Foundations/Bloom/) contains the definitions of hinge motion and the lemmas on constraint logic. [Constructions](Constructions/Blooming/) contains the geometric constructions and the algorithms for testing motions.

## Offline verification

The [release archive](https://github.com/viglietta/sequential-blooming/releases/download/proof/blooming-lean.zip) and the [repository](https://github.com/viglietta/sequential-blooming) contain the same sources, including the libraries, their licenses and the Lake configuration. The [SHA-256 checksum](https://github.com/viglietta/sequential-blooming/releases/download/proof/SHA256SUMS) refers to `blooming-lean.zip`.

With Lean 4.37.1 installed, run the following command in the project directory.

```sh
lake build
```

The build requires no downloads. A first build may take several hours. Set `LEAN_NUM_THREADS` to `1` before starting Lake to limit parallel compilation.

[Audit.lean](Audit.lean) checks the dependencies of every project theorem. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. To display the reports again, run

```sh
lake env lean Audit.lean
```

For an independent check of the compiled project declarations, run

```sh
lake env lean --run Replay.lean
```

[Replay.lean](Replay.lean) obtains the import order from Lake and replays the project declarations in the Lean kernel. It uses the compiled libraries as dependencies.

## Reading the proof

The [decision languages](Proof/BloomTotal.lean) are defined on all binary words. [BloomSyntax.lean](Proof/BloomSyntax.lean) checks the binary encoding and the rooted tree. [BloomGeometry.lean](Proof/BloomGeometry.lean) checks the polyhedron, its vertices and the hinges. [EndSpace.lean](Proof/EndSpace.lean) checks the net. The theorem `input_checks` gives polynomial-space bounds for these tests. The theorem `reject_invalid` covers both decision problems and both contact rules. [OnceTotal.lean](Proof/OnceTotal.lean) proves NP-hardness. No NP upper bound is claimed.

The decision input consists of the polyhedron and the net. The theorem `shortest_blooming_output` gives two polynomial-time maps on the same source word. The first produces the instance of Theorem 3. The second gives the sequence of hinges, the interrupted hinge and the stopping angle. Lean proves that this motion is valid and shortest for the accompanying instance. An arbitrary proposed motion is not part of the decision input.

[MotionResults.lean](Proof/MotionResults.lean) imports [OnceLogicOrder.lean](Constructions/Blooming/OnceLogicOrder.lean), which expresses a once-per-hinge blooming as a permutation of the hinges with each rotation checked throughout its turn. For Theorem 2, [OnceLogicSource.lean](Constructions/Blooming/OnceLogicSource.lean) constructs a Boolean formula from a nondeterministic polynomial-time computation. [OnceLogicResult.lean](Constructions/Blooming/OnceLogicResult.lean) combines the reduction with the geometry of the strip. The lemma `once_reduction` applies the integer scaling and gives the result for physical rotations.

For Theorem 3, the proof of hardness starts from polynomial-space computations in [SourceHardness.lean](Bridge/SourceHardness.lean). The conversion to a reachability problem with two prescribed endpoints is in [Compact.lean](Constructions/Blooming/Compact.lean).

[Research announcement](README.md) · [Geometric model](MODEL.md) · [Sources and licenses](licenses/README.md)
