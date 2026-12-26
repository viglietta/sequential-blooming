import Blooming.RealSpaceVectorCost
namespace Bloom.Search.RealSpace.Budget
variable {n : Nat} {r : Packet n} {k l : Nat}
def Path (r : Packet n) (x : Lift) (k : Nat) := Expr r x.den k ∧ Vec r x.num k

namespace Path
variable {x : Lift}
theorem up (h : Path r x k) (e : k ≤ l) : Path r x l :=
  ⟨h.1.up e,h.2.up e⟩
theorem start : Path r Lift.start k :=
  ⟨.o,⟨⟨.o,.z,.z,.z⟩,⟨.z,.o,.z,.z⟩,⟨.z,.z,.o,.z⟩⟩⟩

theorem move (h : Path r x k) (e : 13 ≤ k) (i : Fin n) {q : P} (u : Expr r q 2) :
    Path r (x.move (pinCode r.data i) (axisCode r i) q) (k+8) := by
  have w := Direction.axis (r:=r) i
  have d := Expr.o.add (((u.mul u).up (by decide : 3 ≤ 11)).mul (.c (w.inner w)))
  have s := (Vec.of (Direction.pin i)).mul h.1
  have c := ((h.2.up (Nat.le_succ _)).sub s).wedge (w.up (by omega : 8 ≤ k+2))
  have a := h.2.mul (d.up e)
  have b := c.mul ((Expr.two.mul u).up (by omega))
  have f := (c.wedge (w.up (by omega))).mul ((Expr.two.mul (u.mul u)).up (by omega))
  exact ⟨((d.up e).mul h.1).up (by omega),
    (((a.up (by omega : k+1 ≤ k+5)).add b).up (by omega : k+6 ≤ k+7)).add f⟩

theorem rest (s : Pose n) (j : Fin n) : Expr r (RealSpace.rest s j) k := by
  unfold RealSpace.rest
  split
  · exact .o
  exact .z

theorem back (s : Pose n) (i j : Fin n) : Expr r (RealSpace.back s i j) 2 := by
  unfold RealSpace.back
  apply Expr.z.sub
  split
  · split
    · exact Expr.o.sub (by trivial)
    trivial
  exact rest _ _

theorem push (s : Pose n) (js : List (Fin n)) (h : Path r x k) (e : 13 ≤ k) :
    Path r (RealSpace.push r s js x) (k+8*js.length) := by
  induction js with
  | nil => simpa [RealSpace.push]
  | cons j js ih =>
    rw [RealSpace.push,List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    exact ih.move (by omega) j (rest ..)

theorem pull (s : Pose n) (i : Fin n) (js : List (Fin n)) (h : Path r x k) (e : 13 ≤ k) :
    Path r (RealSpace.pull r s i js x) (k+8*js.length) := by
  induction js generalizing x k with
  | nil => simpa [RealSpace.pull]
  | cons j js ih =>
    rw [RealSpace.pull,List.length_cons,Nat.mul_succ]
    exact (ih (h.move e j (back ..)) (by omega)).up (by omega)

theorem length (f : Face n) : (r.tree.path f).length ≤ n := by
  have h := (r.tree.once f).length_le_of_subset (l₂:=List.finRange n)
    (fun j _ => List.mem_finRange j)
  simpa using h

theorem localPoint (s : Pose n) (i : Fin n) (f : Face n) :
    Path r (RealSpace.localPoint r s i f) (13+8*n) := by
  have e := length (r:=r) f
  exact (pull s i (r.tree.path f) start (le_refl 13)).up (by omega)

theorem earlier (s : Pose n) (i : Fin n) (f : Face n) :
    Path r (RealSpace.earlier r s i f) (13+16*n) := by
  have e := length (r:=r) f
  exact (push s (r.tree.path f) (localPoint s i f) (by omega)).up (by omega)
end Path
end Bloom.Search.RealSpace.Budget
