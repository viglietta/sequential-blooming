import Bloom.CertReference

namespace Bloom.Cert.Ref

structure Test where
  moving : Face
  flat : List Face
  p : Nat
  q : Nat
  src : Face
  i : Nat
  j : Nat
  dst : Face
  reverse : Bool
  deriving Repr

def segment (f : Face) (i j : Nat) : Bool :=
  let t := cycle f
  decide ((i,j) ∈ t.zip (t.tail ++ t.take 1))

namespace Test

def between (r : Test) : List Face :=
  let l := path r.src
  let u := path r.dst
  (l.filter fun x => x ∉ u) ++ (u.filter fun x => x ∉ l)

def others (r : Test) := r.between.filter fun x => x ≠ r.moving

def polygon (r : Test) := (cycle r.dst).filter fun i => ¬(r.dst = .A ∧ i = 17)

def wellFormed (r : Test) : Bool :=
  decide (r.moving ∈ r.between ∧ 0 < r.p ∧ r.p < r.q ∧ 3 ≤ r.polygon.length ∧
    .c ∉ r.between ∧ .H ∉ r.between) &&
  (r.flat.all fun x => x ∈ r.others) && segment r.src r.i r.j

def setting (r : Test) : Pose := fun f =>
  if f = r.moving then some (Expr.integer r.p / Expr.integer r.q)
  else if f ∈ r.flat then some 1 else none

def pose (r : Test) : Row X :=
  let src := place r.setting r.src
  let dst := place r.setting r.dst
  let x := src (if r.reverse then r.j else r.i)
  let y := src (if r.reverse then r.i else r.j)
  let g := r.polygon
  ⟨x,y,dst (g[0]?.getD 0),dst (g[1]?.getD 0),dst (g[2]?.getD 0), (g.drop 3).map dst⟩

def ok (r : Test) : Bool := r.wellFormed && Expr.crosses bounds r.pose

end Test

def templates : List Test :=
  [⟨.A,[],1,50,.a,0,4,.B,false⟩,
   ⟨.a,[.B],1,12,.a,1,0,.B,true⟩,
   ⟨.B,[.a],1,8,.a,1,0,.B,true⟩,
   ⟨.B,[],1,50,.b,7,11,.A,false⟩,
   ⟨.b,[.A],1,12,.b,8,7,.A,true⟩,
   ⟨.A,[.b],1,8,.b,8,7,.A,true⟩,
   ⟨.B,[],1,400,.b,11,13,.D,true⟩,
   ⟨.D,[],1,200,.d,13,11,.B,false⟩,
   ⟨.d,[.A],1,4,.d,13,11,.A,true⟩,
   ⟨.A,[.d],1,5,.d,13,11,.A,true⟩,
   ⟨.D,[.a],1,7,.D,10,13,.a,false⟩,
   ⟨.a,[.D],1,7,.a,1,0,.D,true⟩,
   ⟨.A,[],1,400,.a,4,22,.C,true⟩,
   ⟨.A,[.C],16,1000,.a,4,22,.C,true⟩,
   ⟨.b,[.P],168,1000,.C,6,15,.b,false⟩,
   ⟨.b,[.P,.C],1,7,.b,8,7,.C,true⟩,
   ⟨.P,[.b],183,1000,.C,3,23,.b,false⟩,
   ⟨.P,[.b,.C],169,1000,.C,3,23,.b,false⟩,
   ⟨.B,[.C],16,1000,.C,3,23,.E,false⟩,
   ⟨.B,[.C,.E],1,10000,.C,3,23,.E,false⟩]

def tests := templates ++
  (templates.filter fun r => .G ∈ r.others).map fun r => {r with flat := r.flat ++ [.G]}

structure Barrier where
  setting : Pose
  src : Face
  i : Nat
  j : Nat
  lo : Int
  hi : Int

namespace Barrier

def pose (b : Barrier) : Window X :=
  let src := place b.setting b.src
  let dst := place b.setting .c
  let old := node 6 - O
  ⟨⟨src b.j,src b.i,dst 6,dst 4,dst 15,[]⟩,old,unit old,unit (dst 6-dst 15)⟩

def ok (b : Barrier) : Bool :=
  segment b.src b.i b.j && Expr.pierces bounds b.pose b.lo b.hi

end Barrier

def barriers : List Barrier :=
  [⟨(fun | .C => some (3/4) | _ => none),.A,18,19,561,562⟩,
   ⟨(fun | .P => some (2/125) | _ => none),.A,18,19,1152,1153⟩,
   ⟨(fun | .B => some (3/5) | .c => some beta | _ => none),.B,0,1,2083,2084⟩,
   ⟨(fun | .B => some (1/5) | .c => some 1 | _ => none),.B,0,1,1625,1626⟩,
   ⟨(fun | .B => some 1 | .c => some (24/100) | _ => none),.B,0,1,2268,2269⟩]

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem order_ok : tests.length = 27 ∧ tests.all Test.ok = true := by decide +kernel

theorem barriers_ok : barriers.length = 5 ∧ barriers.all Barrier.ok = true := by decide +kernel

theorem stop_ok : Expr.positive bounds stop && Expr.positive bounds (24/100-stop) &&
    Expr.positive bounds (beta-24/100) && Expr.positive bounds (1-beta) := by decide +kernel

end Bloom.Cert.Ref
