import Bloom.CertCollision

namespace Bloom.Cert.Ref

open V

inductive Param where
  | u | y | h
  deriving DecidableEq, Repr

def centerTick : Param → Int
  | .u => 63645710392357299754795691307457
  | .y => 4004999650225981033358531476500
  | .h => 108119037544287251161436520415293

def bounds (i : Param) : Box :=
  ⟨centerTick i * 10^18 - 10^22, centerTick i * 10^18 + 10^22⟩

abbrev X := Expr Param
abbrev Pt := V X

def u : X := .input .u
def y : X := .input .y
def h : X := .input .h

inductive Face where
  | H | A | a | B | b | C | c | D | d | P | Z | E | G | T
  deriving DecidableEq, Repr

def cycle : Face → List Nat
  | .H => [9,12,11,7,2,5,14,4,0]
  | .A => [7,8,18,19,20,17,2]
  | .a => [1,0,4,22,23,3,21]
  | .B => [0,1,18,8,10,9]
  | .b => [8,7,11,13,10]
  | .C => [3,23,6,15,16,17,20]
  | .c => [6,22,4,14,15]
  | .D => [10,13,12,9]
  | .d => [13,11,12]
  | .P => [5,2,17,16]
  | .Z => [14,5,16,15]
  | .E => [18,1,21,19]
  | .G => [19,21,3,20]
  | .T => [6,23,22]

def path : Face → List Face
  | .H => []
  | .A => [.A]
  | .a => [.a,.G,.A]
  | .B => [.B]
  | .b => [.b,.B]
  | .C => [.C,.P]
  | .c => [.c,.C,.P]
  | .D => [.D]
  | .d => [.d,.D]
  | .P => [.P]
  | .Z => [.Z]
  | .E => [.E,.B]
  | .G => [.G,.A]
  | .T => [.T,.C,.P]

def parent (f : Face) : Face := (path f).tail.headD .H

def anchor (f : Face) : Nat :=
  ((cycle f).filter fun k => k ∈ cycle (parent f)).foldl min 24

def norm (p : Pt) := Expr.sqrt (dot p p)
def unit (p : Pt) := scale (1/norm p) p
def spin (w p : Pt) := p + scale (2/(1+dot w w)) (cross w (p + cross w p))

def axis (k : Pt) (t : X) (p : Pt) :=
  p + scale (2*t/(1+t*t)) (cross k (p + scale t (cross k p)))

def old : Nat → Pt
  | 0 => ⟨200,0,2000⟩
  | 1 => ⟨0,100,-1000⟩
  | 2 => ⟨-200,0,-2200⟩
  | 3 => ⟨-20,90,-1200⟩
  | 4 => ⟨-160+360*u,0,-2500+4500*u⟩
  | 5 => ⟨-196,0,-2230⟩
  | 6 => ⟨-34,81,-1330⟩
  | 7 => ⟨-200,0,-2000⟩
  | 8 => ⟨0,100,1000⟩
  | 9 => ⟨200,0,2200⟩
  | 10 => ⟨20,90,1200⟩
  | 11 => ⟨-(3259/50),0,-(1259/4)⟩
  | 12 => ⟨196,0,2230⟩
  | 13 => ⟨34,81,1330⟩
  | _ => ⟨0,0,0⟩

structure Plane where
  N : Pt
  B : X

def base (i j k : Nat) : Plane :=
  let N := cross (old j - old i) (old k - old i)
  ⟨N,dot N (old i)⟩

def normalized (p : Plane) : Plane := ⟨scale (1/p.N.y) p.N,p.B/p.N.y⟩

def A := normalized (base 7 8 1)
def C := normalized (base 3 6 5)
def a := base 1 0 4
def c := base 6 4 5
def B := base 0 1 8
def H := base 9 12 11
def d0 : Pt := ⟨-2,0,15⟩
def F := unit d0
def O := old 5
def r : Plane := ⟨⟨15,0,-1⟩,0⟩
def s : Plane := ⟨C.N + ⟨1/10000,0,0⟩ - A.N,C.B-A.B-17/1000⟩
def t : Plane := ⟨s.N - scale (1/10000000) r.N,s.B⟩
def P : Plane := let U := axis F y C.N; ⟨U,dot U O⟩
def Z : Plane := ⟨scale (-1) d0,-(dot d0 O)-1/1000⟩
def T : Plane :=
  let n := axis F y (axis (unit (old 6 - O)) (-h) (unit C.N))
  let m := unit a.N
  ⟨n+m,dot n O + dot m (old 6)⟩

def plane : Face → Plane
  | .H => H
  | .A | .E | .G => A
  | .a => a
  | .B => B
  | .b => base 8 7 11
  | .C => C
  | .c => c
  | .D => base 10 13 12
  | .d => base 13 11 12
  | .P => P
  | .Z => Z
  | .T => T

def vertex (p q r : Plane) :=
  scale (1/dot p.N (cross q.N r.N))
    (scale p.B (cross q.N r.N) + scale q.B (cross r.N p.N) + scale r.B (cross p.N q.N))

def node : Nat → Pt
  | 2 => vertex H P A
  | 5 => vertex H P Z
  | 6 => vertex C c T
  | 14 => vertex H c Z
  | 15 => vertex C c Z
  | 16 => vertex C P Z
  | 17 => vertex C P A
  | 18 => vertex A r B
  | 19 => vertex A s r
  | 20 => vertex A s C
  | 21 => vertex A t a
  | 22 => vertex c a T
  | 23 => vertex C a T
  | i => old i

def w (f : Face) : Pt :=
  let u := unit (plane f).N
  let v := unit (plane (parent f)).N
  scale (1/(1 + dot u v)) (cross u v)

abbrev Pose := Face → Option X

def place (st : Pose) (f : Face) (k : Nat) : Pt :=
  (path f).foldl (fun p g =>
    match st g with
    | none => p
    | some t =>
      let o := node (anchor g)
      o + spin (scale t (w g)) (p-o)) (node k)

def Kc := norm (w .c)
def beta := h/Kc
def stop := (Kc-h)/(1+Kc*h)/Kc

end Bloom.Cert.Ref
