import Blooming.RealSpaceSyntax
namespace Bloom.Search.RealSpace
open Spatial
structure Dir where
  x : K
  y : K
  z : K
namespace Dir
noncomputable def val (d : Dir) : V := (d.x.val,d.y.val,d.z.val)
def scale (a : K) (b : Dir) : Dir := ⟨a.mul b.x,a.mul b.y,a.mul b.z⟩
def inner (a b : Dir) : K :=
  ((a.x.mul b.x).add (a.y.mul b.y)).add (a.z.mul b.z)
def wedge (a b : Dir) : Dir :=
  ⟨(a.y.mul b.z).sub (a.z.mul b.y),
   (a.z.mul b.x).sub (a.x.mul b.z),
   (a.x.mul b.y).sub (a.y.mul b.x)⟩
def axis (a b : Dir) : Dir := scale ((K.rat 1).add (a.inner b)).inv (a.wedge b)
@[simp] theorem inner_val (a b : Dir) : (a.inner b).val = dot a.val b.val := rfl
@[simp] theorem wedge_val (a b : Dir) : (a.wedge b).val = cross a.val b.val := rfl
@[simp] theorem scale_val (a : K) (b : Dir) : (scale a b).val = a.val • b.val := rfl
@[simp] theorem axis_val (a b : Dir) : (axis a b).val = vector a.val b.val := by
  rw [axis,scale_val,wedge_val,K.val,K.val,K.val,inner_val,Rat.cast_one,vector]
end Dir

structure Forms where
  x : Form
  y : Form
  z : Form

namespace Forms
def origin : Forms := ⟨.X,.Y,.Z⟩
def of (w : Dir) : Forms := ⟨.of (.c w.x),.of (.c w.y),.of (.c w.z)⟩
def add (u v : Forms) : Forms := ⟨u.x.add v.x,u.y.add v.y,u.z.add v.z⟩
def sub (u v : Forms) : Forms := ⟨u.x.sub v.x,u.y.sub v.y,u.z.sub v.z⟩
def mul (u : Forms) (p : P) : Forms := ⟨u.x.mul p,u.y.mul p,u.z.mul p⟩
def inner (u : Forms) (w : Dir) :=
  ((u.x.mul (.c w.x)).add (u.y.mul (.c w.y))).add (u.z.mul (.c w.z))
def wedge (u : Forms) (w : Dir) : Forms :=
  ⟨(u.z.mul (.c w.y)).sub (u.y.mul (.c w.z)),
   (u.x.mul (.c w.z)).sub (u.z.mul (.c w.x)),
   (u.y.mul (.c w.x)).sub (u.x.mul (.c w.y))⟩
def Bound (u : Forms) (k : Nat) := u.x.Bound k ∧ u.y.Bound k ∧ u.z.Bound k
noncomputable def val (u : Forms) (t : Time) (a : V) : V :=
  (u.x.val t a,u.y.val t a,u.z.val t a)

variable (u v : Forms) (p : P) (w : Dir) (t : Time) (a : V)
@[simp] theorem origin_val : origin.val t a = a := by
  simp [val,origin,Form.X,Form.Y,Form.Z,Form.val,P.o,P.z,P.val,K.val]
@[simp] theorem of_val : (of w).val t a = w.val := by simp [of,val,P.val,Dir.val]
@[simp] theorem add_val : (u.add v).val t a = u.val t a + v.val t a := by
  simp [val,add]
@[simp] theorem sub_val : (u.sub v).val t a = u.val t a - v.val t a := by
  simp [val,sub]
@[simp] theorem mul_val : (u.mul p).val t a = p.val t • u.val t a := by
  simp [val,mul]
@[simp] theorem inner_val : (u.inner w).val t a = dot w.val (u.val t a) := by
  simp [val,inner,P.val,dot,Dir.val]
@[simp] theorem wedge_val : (u.wedge w).val t a = cross w.val (u.val t a) := by
  simp [val,wedge,P.val,cross,Dir.val]

variable {u v p} {k l j : Nat}
theorem start : origin.Bound 0 := by exact ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,
  ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩⟩
theorem of_bound : (of w).Bound 0 :=
  ⟨.of le_rfl,.of le_rfl,.of le_rfl⟩
theorem Bound.add (h : u.Bound k) (g : v.Bound k) : (u.add v).Bound k :=
  ⟨h.1.add g.1,h.2.1.add g.2.1,h.2.2.add g.2.2⟩
theorem Bound.sub (h : u.Bound k) (g : v.Bound k) : (u.sub v).Bound k :=
  ⟨h.1.sub g.1,h.2.1.sub g.2.1,h.2.2.sub g.2.2⟩
theorem Bound.mul (h : u.Bound k) (e : p.deg ≤ j) (s : j+k ≤ l) : (u.mul p).Bound l :=
  ⟨h.1.mul e s,h.2.1.mul e s,h.2.2.mul e s⟩
theorem Bound.inner (h : u.Bound k) (d : Dir) : (u.inner d).Bound k :=
  ((h.1.mul (j:=0) le_rfl (Nat.zero_add _).le).add
    (h.2.1.mul (j:=0) le_rfl (Nat.zero_add _).le)).add
    (h.2.2.mul (j:=0) le_rfl (Nat.zero_add _).le)
theorem Bound.wedge (h : u.Bound k) (d : Dir) : (u.wedge d).Bound k := by
  have b {x : Form} (hx : x.Bound k) {c : K} : (x.mul (.c c)).Bound k :=
    hx.mul (j:=0) le_rfl (Nat.zero_add _).le
  exact ⟨(b h.2.2).sub (b h.2.1),(b h.1).sub (b h.2.2),(b h.2.1).sub (b h.1)⟩
end Forms
end Bloom.Search.RealSpace
