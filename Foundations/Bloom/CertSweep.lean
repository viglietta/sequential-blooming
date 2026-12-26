import Bloom.CertData

namespace Bloom.Cert.Ref.Sweep

open V

abbrev Tag := Option Nat

structure Corner where
  point : Pt
  tag : Tag

def schedule : List Face := [.Z,.c,.b,.d,.E,.B,.C,.c,.P,.T,.D,.A,.G,.a]
def faces : List Face := [.A,.B,.C,.D,.E,.G,.H,.P,.T,.Z,.a,.b,.c,.d]

def before (stage : Nat) (f : Face) : Option X :=
  if f ∈ schedule.take stage then
    if f = .c ∧ stage ≤ 7 then some stop else some 1
  else none

structure Key where
  stage : Nat
  moving : Face
  fixed : Face
  deriving DecidableEq, Repr

def Key.hinge (k : Key) : Face := schedule[k.stage]?.getD .H

def allPairs : List Key :=
  (List.range schedule.length).flatMap fun n =>
    faces.flatMap fun m => faces.filterMap fun f =>
      let k : Key := ⟨n,m,f⟩
      if k.hinge ∈ path m ∧ k.hinge ∉ path f then some k else none

def direct (k : Key) : Bool := decide (k.moving = k.hinge ∧ k.fixed = parent k.hinge)

def omitted : List Key :=
  [⟨0,.Z,.C⟩,⟨0,.Z,.P⟩,
   ⟨6,.C,.A⟩,⟨6,.C,.H⟩,⟨6,.C,.Z⟩,⟨6,.c,.B⟩,⟨6,.c,.a⟩,
   ⟨7,.c,.B⟩,⟨7,.c,.a⟩,
   ⟨8,.C,.A⟩,⟨8,.C,.H⟩,⟨8,.C,.Z⟩,⟨8,.P,.A⟩,⟨8,.P,.Z⟩,
   ⟨11,.A,.C⟩,⟨11,.A,.P⟩]

def expected := allPairs.filter fun k => !direct k && k ∉ omitted

def fixes (f : Face) (i : Nat) : Bool := decide (i ∈ cycle f ∧ i ∈ cycle (parent f))

def retain (f : Face) (i : Tag) : Tag := i.filter (fixes f)

def turn (f : Face) (t : Option X) (v : Corner) : Corner :=
  match t with
  | none => v
  | some z =>
    let o := node (anchor f)
    let a := scale z (w f)
    let p := v.point - o
    let q := scale (2/(1+dot a a)) (cross a (p + cross a p))
    ⟨v.point + q,retain f v.tag⟩

def upward (f g : Face) := (path f).filter fun x => x ∉ path g
def between (f g : Face) := upward f g ++ (upward g f).reverse

def side (n : Nat) (f frame : Face) : List Corner :=
  (cycle f).map fun i =>
    (between f frame).foldl (fun v z =>
      let t := before n z
      turn z (if z ∈ path f then t else t.map Neg.neg) v) ⟨node i,some i⟩

inductive Part where
  | whole | first | last
  deriving Repr, DecidableEq

structure Leaf where
  key : Key
  part : Part
  q : V Int
  deriving Repr

def Key.lo (k : Key) := before k.stage k.hinge
def Key.hi (k : Key) : X := if k.stage = 1 then stop else 1
def Key.mid (k : Key) : X := (k.lo.getD 0 + k.hi)/2

namespace Leaf

def start (l : Leaf) : Option X :=
  if l.part = .last then some l.key.mid else l.key.lo
def finish (l : Leaf) : X :=
  if l.part = .first then l.key.mid else l.key.hi

def source (l : Leaf) := side l.key.stage l.key.moving l.key.hinge
def fixed (l : Leaf) := side l.key.stage l.key.fixed (parent l.key.hinge)
def left (l : Leaf) := l.source.map (turn l.key.hinge l.start)
def right (l : Leaf) := l.source.map (turn l.key.hinge (some l.finish))

def tangent (l : Leaf) : List Corner :=
  let f := l.key.hinge
  let s := l.start.getD 0
  let t := l.finish
  let o := node (anchor f)
  let a := w f
  let d := (t-s)/(1+s*t*dot a a)
  l.left.map fun p =>
    ⟨p.point + scale d (cross a (p.point-o)),retain f p.tag⟩

def moving (l : Leaf) := l.left ++ l.tangent ++ l.right

def common (l : Leaf) :=
  (List.range 24).filter fun i =>
    (l.moving.any fun c => c.tag == some i) && (l.fixed.any fun c => c.tag == some i)

def extra (l : Leaf) : Tag :=
  match l.common with
  | [1,21] => some 3
  | [8,18] => some 1
  | [17,20] => some 3
  | [3,20] => some 17
  | _ => none

def exempt (l : Leaf) : Tag → Bool
  | none => false
  | some i => decide (i ∈ l.common ∨ l.extra = some i)

def residual (l : Leaf) := l.common.filter (fixes l.key.hinge)

def later (l : Leaf) (i : Nat) :=
  (between l.key.moving l.key.fixed).filter fun f => !(fixes f i)

def releases (l : Leaf) : List (Nat × Nat) :=
  l.residual.filterMap fun i =>
    ((List.range schedule.length).find? fun n =>
      decide (l.key.stage < n ∧ (schedule[n]?.getD .H) ∈ l.later i)).map fun n => (i,n)

def metadata (l : Leaf) : Bool :=
  let u := l.key.moving
  let v := l.key.fixed
  let fs := between u v
  let edge := fun i j f => segment f i j || segment f j i
  let extension := match l.extra with
    | none => true
    | some i =>
      match [u,v].filter (fun f => i ∈ cycle f) with
      | [f] => (cycle f).any fun j => !(l.exempt (some j))
      | _ => false
  let adjacency := match l.common with
    | [] | [_] => true
    | [i,j] => edge i j u && edge i j v
    | _ => false
  extension && adjacency && decide (l.residual.length ≤ 1) &&
  (l.common.all fun i =>
    decide (i ∈ cycle u ∧ i ∈ cycle v) &&
    fs.all fun f => (before l.key.stage f).isNone || fixes f i) &&
  (l.residual.all fun i =>
    (l.later i).isEmpty || l.releases.any fun a => a.1 == i)

def direction (q : V Int) : Pt :=
  ⟨.integer q.x,.integer q.y,.integer q.z⟩

def difference (l : Leaf) (p r : Corner) : Pt :=
  let z := p.point - r.point
  match l.common with
  | [i,j] => cross (node i - node j) z
  | _ => z

def strict (l : Leaf) (p r : Corner) : Bool :=
  (l.exempt p.tag && l.exempt r.tag) ||
    Expr.positive bounds (dot (direction l.q) (l.difference p r))

def check (l : Leaf) : Bool :=
  l.metadata && Expr.positive bounds (l.finish - l.start.getD 0) &&
    l.moving.all fun p => l.fixed.all fun r => l.strict p r

end Leaf

structure Hint where
  key : Key
  q : V Int
  q' : Option (V Int)
  deriving Repr

def Hint.leaves (c : Hint) : List Leaf :=
  match c.q' with
  | none => [⟨c.key,.whole,c.q⟩]
  | some q => [⟨c.key,.first,c.q⟩,⟨c.key,.last,q⟩]

def Hint.check (c : Hint) : Bool := c.leaves.all Leaf.check

end Bloom.Cert.Ref.Sweep
