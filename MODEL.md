# Geometric model

**Giovanni Viglietta** · Supplement to the [research announcement](README.md)

The cuts and the resulting flat net are prescribed. We ask whether the net admits an uninterrupted sequential blooming, with or without the requirement that each hinge open exactly once. Any hinge may turn, and the contact rule applies throughout each rotation.

## 1. The cut surface and the prescribed net

The surface consists of the rigid, zero-thickness faces of a bounded convex polyhedron with nonempty interior. Each face is a maximal planar polygon. The uncut edges are hinges, and the graph joining faces across these hinges is a tree.

A cut creates distinct copies of points along its two sides. These copies initially coincide and may separate during the motion. Points joined by a retained hinge remain identified, including at vertices connected through a chain of hinges. In a **strict net**, all faces lie in one plane and two points coincide exactly when the hinges identify them. Even contact between two unrelated corners is excluded in the final position. [Solid.lean](Constructions/Blooming/Solid.lean) specifies this condition for both contact rules.

The [input](Constructions/Blooming/Target.lean) lists the vertices and gives an oriented supporting plane for each face. One face is the root. For every other face we specify its parent in the hinge tree and a point on the common edge. Coordinates and plane coefficients are rational numbers written in binary. In the integer version, all vertex coordinates must be integers.

The [input checker](Proof/BloomTotal.lean) verifies that the half-spaces bound a three-dimensional convex polyhedron, that every listed plane defines a distinct facet, and that the vertex list is exhaustive and contains only vertices. The order of the vertices is immaterial and repetitions are allowed. The checker verifies the parent relations and the hinges, and in both versions of the motion problem it verifies that the flat arrangement has no contacts except those forced by the uncut hinges.

All three theorems hold when the vertex coordinates are required to be integers. The coefficients of the supporting planes and the coordinates of the specified points on the hinges may still be rational. We multiply all lengths by [the product of the denominators](Constructions/Blooming/GridFactor.lean) of the vertex coordinates. The [same change of scale](Constructions/Blooming/Dilate.lean) carries each moving face to its new position throughout every turn. Two points coincide after scaling exactly when they coincided before. Thus the two polyhedra admit the same sequences of hinge motions, including partial turns.

## 2. Permitted moves and contact

A move rotates one hinge in one direction, keeping every other hinge angle fixed. Hinge angles stay in the closed interval between their folded and flat values. The two groups of faces on either side rotate relative to each other as rigid bodies. Either group may contain many faces. No prescribed order or restriction to leaves of the tree applies.

In an **uninterrupted sequential blooming**, a hinge must reach its folded or flat position before another hinge moves. The same hinge may open, close and reopen, subject to the [contact rule](Foundations/Bloom/Motion.lean).

| Rule | Condition throughout the motion |
| --- | --- |
| Interior | The relative interiors of distinct faces must remain disjoint. Contact involving a boundary point is permitted. |
| No recontact | Once two points of the cut surface occupy distinct positions, they must remain apart. An initial contact may persist or disappear. |

The corresponding definitions in [Motion.lean](Foundations/Bloom/Motion.lean#L59-L63) are `Weak` and `Strict`. The no-recontact rule allows an initial contact to persist for some time. The [immediate separation rule in General Blooming](https://github.com/viglietta/general-blooming/blob/proof/MODEL.md#contact-during-the-motion) requires the two copies of a cut point to separate immediately unless the hinges identify them.

This distinction affects reversibility. Under the interior rule, a legal move can always be retraced. Under the no-recontact rule, immediately reversing a move that separated the two sides of a cut would restore a forbidden contact.

All three theorems hold under either rule. In Theorem 1, the blooming with one interruption satisfies the no-recontact rule, and even the interior rule excludes every uninterrupted sequential blooming.

In Theorem 2, the moves form a [permutation of the hinges](Constructions/Blooming/OnceLogicOrder.lean). The reduction gives the same net under both rules. A satisfying assignment yields an opening order that meets the no-recontact rule. Conversely, any order meeting the interior rule yields a satisfying assignment.

**Why every shortest sequential blooming in the reduction for Theorem 3 has one interruption.** With *H* hinges, the reduction supplies a sequential blooming in *H* + 1 moves. Every uninterrupted sequential blooming must [turn the designated hinge at least three times](Results.lean#L57). The other *H* − 1 hinges must each move at least once, so avoiding interruptions takes at least *H* + 2 moves whenever it is possible.

A blooming in *H* moves would open each hinge exactly once. This is impossible by the preceding bound. In *H* + 1 moves, exactly one hinge moves twice. Its two moves must be separated by another hinge’s motion, since otherwise they could be combined. Thus every shortest sequential blooming has exactly one interruption.

## 3. From algebraic coordinates to physical rotations

In an uninterrupted sequential blooming with $H$ hinges, there are at most $2^H$ configurations between moves. To determine whether a move is legal, the proof must also account for every intermediate position.

Let $a$ and $b$ be the outward unit normals of two hinged faces in the folded position. Set $w=(a\times b)/(1+a\cdot b)$ and $k=\lVert w\rVert>0$. The vector $w$ points along the hinge axis. As the algebraic parameter $s$ runs from 0 to 1, the opening angle increases from zero to $2\arctan k$. The fraction of the physical turn completed is

$$\arctan(sk)/\arctan k.$$

This function is a strictly increasing bijection of the unit interval. The two descriptions therefore visit exactly the same positions in the same order. Order matters under the no-recontact rule because the legality of a contact depends on whether the points have previously separated.

[Angles.lean](Proof/Angles.lean) proves the equivalence for opening and closing turns under both rules. In the [blooming computed by the reduction](Constructions/Blooming/CornerAngle.lean), the interruption is specified by a rational fraction of the **physical opening angle**.

## 4. Why the 71-face example requires an interruption

The 71-face example uses a two-vertex instance of [Nondeterministic Constraint Logic (NCL)](https://erikdemaine.org/papers/NCL_TCS/). Three parallel edges of weights 2, 1 and 1 join the vertices. Orient them so that each vertex receives total weight at least 2. A legal transition reverses one edge while preserving this condition.

The total weight is 4, so each vertex must receive exactly 2. The two light edges must point opposite to the heavy edge. There are exactly two legal orientations, and no single edge can be reversed in either one.

The construction encodes a starting orientation and a target orientation in the geometry of a polyhedron. The essential geometric step is to prove that **every uninterrupted sequential blooming yields a legal sequence of edge reversals**. Conversely, a legal route between the orientations yields an uninterrupted sequential blooming under the no-recontact rule.

| Starting and target orientations | Consequence for the prescribed net |
| --- | --- |
| Different | An interruption is unavoidable, even under the interior rule. |
| Identical | An uninterrupted sequential blooming exists under either rule. A distinguished hinge must open, close and reopen. Its possible move counts are exactly the odd integers starting at three. |

Both polyhedra have 71 faces, 138 vertices and the same 70 retained hinges. In both cases a shortest sequential blooming takes 71 moves and interrupts one hinge. Only the second admits an uninterrupted sequential blooming, which takes at least 72 moves.

The discrete calculation is in [ExampleGraph.lean](Constructions/Blooming/ExampleGraph.lean) in the archive. [BloomingFamily.lean](Constructions/Blooming/BloomingFamily.lean) gives the geometric construction. [GridFamily.lean](Constructions/Blooming/GridFamily.lean) proves the result with integer vertex coordinates.

## 5. How the gadgets test a reversal

**Vertex constraints.** During the simulation, a folded data hinge represents 1 and a flat one represents 0. For each of the three edges incident to a vertex, let $a$, $b$ or $c$ indicate whether it points inward. At an AND vertex, $a$ represents the heavy edge. The two auxiliary hinges $u,v$ belong to this vertex alone. They allow the equation to hold for several different amounts of incoming weight.

| Vertex | Equation | When can the auxiliary bits satisfy it? |
| --- | --- | --- |
| AND | $2a+b+c+u+v=4$ | The heavy edge points inward or both light edges do. |
| OR | $a+b+c+u+v=3$ | At least one edge points inward. |

At an AND vertex the incoming weight ranges from 0 to 4. The two auxiliary hinges can add 0, 1 or 2, so the sum can reach 4 exactly when the incoming weight is at least 2. At an OR vertex we count incoming edges, and the same reasoning gives a minimum of one.

**Combining the equations.** Suppose two OR vertices have sums $A$ and $B$, including their auxiliary hinges. We want both sums to equal 3. Adding them would lose information, since $2+4=3+3$. Instead we require $10A+B=33$. Since $B$ lies between 0 and 5, the units digit is exactly $B$. It must be 3, which forces $A=3$ as well. In the full construction each local equation gets its own decimal place. A hinge that appears in several equations receives the sum of its contributions to those places.

**Comparing two orientations.** The strip stores two lists of directions, $X$ and $Y$. Each list has $m$ positions, including two extra positions that mark the prescribed start and target. Two hinges represent the two possible values at each position. When the selector changes sides, exactly one hinge in each pair must be folded. Further equations count the positions where $X$ and $Y$ agree. The number of agreements plus one auxiliary bit must equal $m$. The bit can supply a missing agreement at one position, but cannot supply two.

**The selector hinge.** During the simulation, the clearance between faces restricts how many of the paired hinges in each group can be folded. The following counts exclude auxiliary hinges.

| Selector | Count in $X$ | Count in $Y$ |
| --- | --- | --- |
| Folded | $m$ | $m$ or $m-1$ |
| Flat | $m$ or $m+1$ | $m$ |

With the selector folded, turning any one of the paired hinges in $X$ would violate its count. With the selector flat, the same holds for $Y$. A selector turn leaves both groups unchanged, so both counts must equal $m$ for the turn to succeed.

**Why the weighted sum must equal its target.** Let $T$ be the number formed from the right sides of all the equations. The agreement count, which can exceed 9, occupies the leading digits. Each of the other sums is at most 6, so it stays in its assigned decimal place. When both groups have exactly $m$ of their paired hinges folded, avoiding collisions requires the weighted sum to be at most $T$ with the selector folded and at least $T$ with it flat. Only the selector moves during the turn, so the sum stays fixed. It must equal $T$, which forces every equation to hold.

The archive contains the arithmetic construction in [CompactGraph.lean](Constructions/Blooming/CompactGraph.lean) and the analysis of selector turns in [LogicRead.lean](Foundations/Bloom/LogicRead.lean).

[Research announcement](README.md) · [Verification and source guide](VERIFY.md)
