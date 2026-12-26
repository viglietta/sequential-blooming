import Blooming.RealSpaceHeight
namespace Bloom.Search.RealSpace.Budget
variable {n : Nat} {r : Packet n} {k l : Nat}

def Direction (r : Packet n) (u : Dir) (k : Nat) :=
  Scalar r u.x k ∧ Scalar r u.y k ∧ Scalar r u.z k

def Aff (r : Packet n) (a : Form) (k : Nat) :=
  Expr r a.a k ∧ Expr r a.b k ∧ Expr r a.c k ∧ Expr r a.d k

def Vec (r : Packet n) (a : Forms) (k : Nat) :=
  Aff r a.x k ∧ Aff r a.y k ∧ Aff r a.z k

namespace Direction
variable {u v : Dir} {a : K}
theorem up (h : Direction r u k) (e : k ≤ l) : Direction r u l :=
  ⟨h.1.up e,h.2.1.up e,h.2.2.up e⟩
theorem scale (h : Direction r u k) (g : Scalar r a k) :
    Direction r (Dir.scale a u) (k+1) :=
  ⟨g.mul h.1,g.mul h.2.1,g.mul h.2.2⟩
theorem inner (h : Direction r u k) (g : Direction r v k) :
    Scalar r (u.inner v) (k+3) :=
  ((h.1.mul g.1).add (h.2.1.mul g.2.1)).add ((h.2.2.mul g.2.2).up (by omega))
theorem wedge (h : Direction r u k) (g : Direction r v k) :
    Direction r (u.wedge v) (k+2) :=
  ⟨(h.2.1.mul g.2.2).sub (h.2.2.mul g.2.1),
    (h.2.2.mul g.1).sub (h.1.mul g.2.2),(h.1.mul g.2.1).sub (h.2.1.mul g.1)⟩
theorem normal (f : Face n) : Direction r (normalCode r.data f) k :=
  ⟨.input _,.input _,.input _⟩
theorem pin (i : Fin n) : Direction r (pinCode r.data i) k :=
  ⟨.input _,.input _,.input _⟩
theorem unit (f : Face n) : Direction r (unitCode r.data f) 2 :=
  (normal f).scale (Scalar.radicand f).inv
theorem axis (i : Fin n) : Direction r (axisCode r i) 8 := by
  have a := unit (r:=r) i.succ
  have b := unit (r:=r) (r.tree.parent i)
  exact ((a.wedge b).up (by decide : 4 ≤ 7)).scale (Scalar.one.add (a.inner b)).inv
end Direction

namespace Aff
variable {a b : Form} {p : P}
theorem up (h : Aff r a k) (e : k ≤ l) : Aff r a l :=
  ⟨h.1.up e,h.2.1.up e,h.2.2.1.up e,h.2.2.2.up e⟩
theorem of (h : Expr r p k) : Aff r (.of p) k := ⟨.z,.z,.z,h⟩
theorem drop (h : Aff r a k) : Aff r a.drop k := ⟨h.2.1,h.2.2.1,.z,h.2.2.2⟩
theorem mul (h : Aff r a k) (u : Expr r p k) : Aff r (a.mul p) (k+1) :=
  ⟨u.mul h.1,u.mul h.2.1,u.mul h.2.2.1,u.mul h.2.2.2⟩
theorem add (h : Aff r a k) (u : Aff r b k) : Aff r (a.add b) (k+1) :=
  ⟨h.1.add u.1,h.2.1.add u.2.1,h.2.2.1.add u.2.2.1,h.2.2.2.add u.2.2.2⟩
theorem sub (h : Aff r a k) (u : Aff r b k) : Aff r (a.sub b) (k+1) :=
  ⟨h.1.sub u.1,h.2.1.sub u.2.1,h.2.2.1.sub u.2.2.1,h.2.2.2.sub u.2.2.2⟩
end Aff

namespace Vec
variable {a b : Forms} {p : P} {u : Dir}
theorem up (h : Vec r a k) (e : k ≤ l) : Vec r a l :=
  ⟨h.1.up e,h.2.1.up e,h.2.2.up e⟩
theorem of (d : Direction r u k) : Vec r (.of u) k :=
  ⟨.of (.c d.1),.of (.c d.2.1),.of (.c d.2.2)⟩
theorem mul (h : Vec r a k) (u : Expr r p k) : Vec r (a.mul p) (k+1) :=
  ⟨h.1.mul u,h.2.1.mul u,h.2.2.mul u⟩
theorem add (h : Vec r a k) (g : Vec r b k) : Vec r (a.add b) (k+1) :=
  ⟨h.1.add g.1,h.2.1.add g.2.1,h.2.2.add g.2.2⟩
theorem sub (h : Vec r a k) (g : Vec r b k) : Vec r (a.sub b) (k+1) :=
  ⟨h.1.sub g.1,h.2.1.sub g.2.1,h.2.2.sub g.2.2⟩
theorem wedge (h : Vec r a k) (d : Direction r u k) : Vec r (a.wedge u) (k+2) :=
  ⟨(h.2.2.mul (.c d.2.1)).sub (h.2.1.mul (.c d.2.2)),
    (h.1.mul (.c d.2.2)).sub (h.2.2.mul (.c d.1)),
    (h.2.1.mul (.c d.1)).sub (h.1.mul (.c d.2.1))⟩
theorem inner (h : Vec r a k) (d : Direction r u k) : Aff r (a.inner u) (k+3) :=
  ((h.1.mul (.c d.1)).add (h.2.1.mul (.c d.2.1))).add
    ((h.2.2.mul (.c d.2.2)).up (by omega))
end Vec
end Bloom.Search.RealSpace.Budget
