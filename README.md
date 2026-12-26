# Uninterrupted sequential blooming of convex polyhedra is PSPACE-complete

**Giovanni Viglietta** · Research announcement and Lean 4 formalization

A *net* of a convex polyhedron is a connected planar arrangement of its faces obtained by cutting the surface along selected edges and flattening it without overlap. Each uncut edge acts as a hinge. In the prescribed net, the only contacts between faces are those forced by the hinges. A *blooming* is a continuous motion that unfolds the cut surface into its prescribed net while keeping the faces rigid and their interiors disjoint.

A **sequential blooming** consists of finitely many **moves**, each rotating one hinge in one direction while all other hinge angles remain fixed. Each hinge angle stays between its folded and flat values. An **interruption** occurs when a hinge stops partway and another hinge moves. An **uninterrupted sequential blooming** has no such interruptions. Such a blooming can always be described by moves that take a hinge from its folded position to the flat position or vice versa. A hinge may open, close and reopen.

In [*Blooming caterpillars*](https://11011110.github.io/blog/2025/02/24/blooming-caterpillars.html), David Eppstein raised the following question, restated here in our terminology.

*Does every net of a convex polyhedron admit an uninterrupted sequential blooming in which each hinge opens exactly once?*

## Main results

**Theorem 1.** There exists a convex polyhedron with 71 faces and a net for which **one interruption is necessary and sufficient** in a sequential blooming.

This answers Eppstein’s question in the negative. An interruption remains necessary even if hinges may close and reopen arbitrarily many times.

**Theorem 2.** Deciding whether a prescribed net of a convex polyhedron admits an uninterrupted sequential blooming in which each hinge opens exactly once is **NP-hard**.

**Theorem 3.** Deciding whether a prescribed net of a convex polyhedron admits an uninterrupted sequential blooming is **PSPACE-complete**.

For each instance it produces, the reduction also gives a sequential blooming using the fewest possible moves. **Every shortest sequential blooming of the resulting net has exactly one interruption.** Deciding whether more moves suffice to eliminate that interruption is PSPACE-complete.

All three theorems hold with **integer vertex coordinates on the polyhedron**. In Theorems 2 and 3, an input that fails to describe a convex polyhedron and a net of it is rejected.

**Corollary.** Both hardness results hold even if exactly 3 faces meet at every vertex, the tree of faces joined by hinges has exactly 7 leaves, and the tree of cuts on the vertices of the polyhedron has exactly 6 leaves.

In both constructions the tree of faces has just 3 branching vertices. Only the length of a single chain varies.

The results hold under either of the [two contact rules](MODEL.md#2-permitted-moves-and-contact). Under the more restrictive rule, two points that have separated may never touch again.

[Geometric model](MODEL.md) · [Complete Lean sources](https://github.com/viglietta/sequential-blooming/releases/download/proof/blooming-lean.zip) · [Verification instructions](VERIFY.md) · [Citation](CITATION.cff)

## Proof strategy

For Theorems 1 and 3, we start with two legal orientations of a [Nondeterministic Constraint Logic (NCL)](https://erikdemaine.org/papers/NCL_TCS/) graph. We construct a convex polyhedron and prescribe its cuts so that **an uninterrupted sequential blooming exists exactly when legal edge reversals connect the two orientations**.

### How the hinges simulate a reversal

A strip of narrow faces records an orientation of the graph. Each edge has two hinges, one folded and the other flat. Which one is folded tells us the direction of the edge.

Reversing an edge takes two hinge turns. In between, the pair represents neither direction. We therefore keep two copies of the orientation on the strip. One stays fixed while we prepare the next orientation in the other. Turning a separate hinge, the *selector*, exchanges their roles.

### How a collision prevents an illegal move

The selector should turn all the way only if both copies satisfy every AND and OR constraint and differ on at most one edge.

We express each requirement as an equation. For example, at an OR vertex we count the incoming edges. Two extra hinges each contribute 1 when folded and 0 when flat. We can bring the total to 3 precisely when at least one edge points inward. The [geometric model](MODEL.md) shows how to combine all the equations into a single weighted sum with a prescribed value.

The hinge angles determine the tilt of the face at the far end of the strip. We choose them so that this face hits another face if the sum is too large with the selector folded, or too small with the selector flat. Since only the selector moves during its turn, the sum stays fixed. To avoid both collisions, it must equal the prescribed value.

### Why the simulation cannot be skipped

Every uninterrupted sequential blooming must bring the strip into position and later release it, even if some hinges close and reopen. On the way in, the end face can pass a corner only with the starting orientation in place. On the way out, it can clear an edge only with the target orientation in place.

In between, each selector turn either preserves the current orientation or reverses one edge legally. Conversely, given a legal path, we show how to perform every hinge turn along it without collisions.

### What one interruption changes

Holding the selector partway open lets the end face pass the corner with the target orientation already in place. We can then finish opening the selector and unfold the remaining faces, even if no legal path exists.

For Theorem 1, join two vertices by three edges of weights 2, 1 and 1. The heavy edge must point one way and both light edges the other. In either orientation each vertex receives exactly the required weight of 2, so no edge can reverse. Applying the construction to these two disconnected orientations gives the 71-face example.

### Opening each hinge exactly once

For Theorem 2 we modify the strip to encode a Boolean formula in 3-CNF. Each of the two copies now records a bit for each literal and two control bits. Each clause requires at least one of its literals to have value 1. When both control bits are 1, the bits for each variable and its negation must be complementary.

Entry requires the first control bit of the first copy to be 1. Exit requires the second control bit of the second copy to be 1. The hinge recording this second bit must therefore still be folded at exit. Since no hinge can close, it was already folded at entry.

At entry the two copies satisfy the constraints and differ in at most one bit. Hence at least one copy has both control bits set to 1 and gives a satisfying assignment. Conversely, a satisfying assignment lets us prepare two identical copies, open the selector once and finish the blooming.

### Why the problem is PSPACE-complete

For Theorem 3 we use a generalization of NCL in which a direction can occur in more than two constraints. Lean verifies that this variant can simulate polynomial-space computations and that the construction takes polynomial time.

To obtain integer vertex coordinates, we multiply all lengths by a common denominator. Every point of a moving face follows the same trajectory up to this change of scale. The number of bits needed to write the multiplier is at most the sum of the bit lengths of the denominators. The conversion takes polynomial time.

For the upper bound, each of the $H$ hinges is folded or flat between moves. We can search the resulting $2^H$ possible configurations in polynomial space, using exact polynomial calculations to check for collisions throughout each turn.

## Scope and open questions

The 71-face polyhedron in Theorem 1 has a combinatorially identical companion with the same cuts. In both cases, a shortest sequential blooming takes 71 moves and never closes a hinge. **Only the companion admits an uninterrupted sequential blooming.** It takes at least 72 moves because one hinge must open, close and reopen.

For every positive integer $r$, the construction gives such a pair with $38r + 33$ faces and $76r + 62$ vertices per polyhedron. The minimum is $38r + 33$ moves in both cases.

**Open questions.** Does the once-per-hinge problem belong to NP for arbitrary rational vertex coordinates? What is the minimum number of faces for which one interruption can be necessary and sufficient? More generally, does every prescribed net admit a blooming when hinges may move simultaneously? See [Demaine et al., *Continuous Blooming of Convex Polyhedra*](https://erikdemaine.org/papers/Blooming_GC/).

## Guide to the formal proof

The following files contain the main definitions, theorem statements and proofs in Lean 4.

| Subject | Lean source |
| --- | --- |
| Main results | [Theorem 1](Results.lean#L207) · [Theorem 2](Results.lean#L222) · [Theorem 3](Results.lean#L228) |
| Both reductions with 7 hinge leaves and 6 cut leaves | [Repeated turns](Results.lean#L275) · [Once per hinge](Results.lean#L283) · [LeafProfile.lean](Foundations/Bloom/LeafProfile.lean) |
| The companion family | [General case](Results.lean#L313) · [71 faces](Results.lean#L320) |
| Convexity, hinges and the prescribed net | [Solid.lean](Constructions/Blooming/Solid.lean) |
| Hinge rotations and contact between faces | [Motion.lean](Foundations/Bloom/Motion.lean) |
| Input encoding and validation | [Target.lean](Constructions/Blooming/Target.lean) · [BloomSyntax.lean](Proof/BloomSyntax.lean) · [BloomGeometry.lean](Proof/BloomGeometry.lean) · [EndSpace.lean](Proof/EndSpace.lean) |
| The shortest blooming produced by the reduction | [CornerAngle.lean](Constructions/Blooming/CornerAngle.lean) |
| The 71-face example and its generalization | [GridFamily.lean](Constructions/Blooming/GridFamily.lean) |
| NP-hardness of opening each hinge exactly once | [OnceLogicResult.lean](Constructions/Blooming/OnceLogicResult.lean) · [OnceLogicOrder.lean](Constructions/Blooming/OnceLogicOrder.lean) |
| PSPACE-completeness | [BloomTotal.lean](Proof/BloomTotal.lean) · [IntegerBlooming.lean](Constructions/Blooming/IntegerBlooming.lean) |
| Conversion to integer vertex coordinates | [GridMachine.lean](Constructions/Blooming/GridMachine.lean) |
| Equivalence with rotations measured by physical angle | [Angles.lean](Proof/Angles.lean) |

The [71-face theorem](Results.lean#L207) is an existence result. The construction uses a sufficiently small rational parameter before rescaling.

## Verification and acknowledgments

The [offline archive](https://github.com/viglietta/sequential-blooming/releases/download/proof/blooming-lean.zip) includes the proofs and all library sources. With Lean 4.37.1 installed, run `lake build` in the extracted directory. The [verification guide](VERIFY.md) describes the axiom checks and the optional kernel replay.

The proof uses the constraint-logic reduction from our work on single-cut exchanges and the model of computation from [Robert D. Barish’s formalization](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5).

[Contributions and sources](VERIFY.md#contributions-and-sources) · [Licenses](licenses/README.md)

The author used OpenAI Codex to formalize and check the proof.
