import Bloom.CertAlias

namespace Bloom.Cert.Ref.Sweep.Collapsed
open V

def label (i : Nat) : Nat := if i = 16 then 5 else if i = 17 then 2 else i

def keeps (f : Face) (i : Nat) :=
  fixes f i || decide (f = .C ∧ (i = 5 ∨ i = 2)) || decide (f = .a ∧ i = 1)

def shift (f : Face) (s : Option X) (p : Corner) : Corner :=
  ⟨(turn f s p).point,if s.isNone then p.tag else p.tag.filter (keeps f)⟩

def localSide (n : Nat) (f frame : Face) : List Corner :=
  (cycle f).map fun i =>
    (between f frame).foldl (fun v z =>
      let t := before n z
      shift z (if z ∈ path f then t else t.map Neg.neg) v) ⟨node i,some (label i)⟩

structure Rule where
  key : Key
  base : Nat
  second : Option Nat
  extra : Bool
  q : V Int
  deriving Repr

def rules : List Rule :=
  [⟨⟨0,.Z,.C⟩,5,some 15,false,⟨5000000000000000,-1089787234042555,2399999999999999⟩⟩,
   ⟨⟨0,.Z,.P⟩,5,none,false,⟨4000000000000000,0,-1733333333333334⟩⟩,
   ⟨⟨6,.C,.A⟩,2,some 20,true,⟨4000000000000000,-1425531914893618,0⟩⟩,
   ⟨⟨6,.C,.H⟩,2,some 5,false,⟨-4000000000000000,-574468085106384,0⟩⟩,
   ⟨⟨6,.C,.Z⟩,5,none,false,⟨-1092340425531919,1999999999999997,6000000000000000⟩⟩,
   ⟨⟨8,.C,.A⟩,2,none,false,⟨-1346028091231911,5000000000000000,-289070421700362⟩⟩,
   ⟨⟨8,.C,.H⟩,2,some 5,false,⟨-4000000000000000,-750976866358431,0⟩⟩,
   ⟨⟨8,.C,.Z⟩,5,none,false,⟨-1315497116435738,2960398974432874,7000000000000000⟩⟩,
   ⟨⟨8,.P,.A⟩,2,none,false,⟨4000000000000000,0,-2360000000000001⟩⟩,
   ⟨⟨8,.P,.Z⟩,5,none,false,⟨-4000000000000000,0,1733333333333332⟩⟩,
   ⟨⟨11,.A,.C⟩,2,none,false,⟨5000000000000000,1323999136369387,1870658821485751⟩⟩,
   ⟨⟨11,.A,.P⟩,2,none,false,⟨4000000000000000,1063036766387742,2402492235949962⟩⟩]

def pending : List Key := [⟨6,.c,.B⟩,⟨6,.c,.a⟩,⟨7,.c,.B⟩,⟨7,.c,.a⟩]

theorem coverage : omitted.filter (fun k => k ∉ pending) = rules.map Rule.key ∧
    rules.length = 12 := by decide +kernel

namespace Rule
def leaf (r : Rule) : Leaf := ⟨r.key,.whole,r.q⟩
def source (r : Rule) := localSide r.key.stage r.key.moving r.key.hinge
def fixed (r : Rule) := localSide r.key.stage r.key.fixed (parent r.key.hinge)
def left (r : Rule) (p : Corner) := shift r.key.hinge r.leaf.start p
def right (r : Rule) (p : Corner) := shift r.key.hinge (some r.leaf.finish) p
def tangent (r : Rule) (p : Corner) : Corner :=
  ⟨(r.leaf.mid p).point,(r.left p).tag.filter (keeps r.key.hinge)⟩

def moving (r : Rule) := r.source.map r.left ++ r.source.map r.tangent ++ r.source.map r.right

def allowed (r : Rule) (i : Nat) := decide (i = r.base ∨ r.second = some i)
def accept (r : Rule) (i : Nat) := r.allowed i || (r.extra && i == 3)

def test (r : Rule) (p : Pt) : X :=
  let d := p - node r.base
  let v := match r.second with
    | none => d
    | some i => cross (node r.base - node i) d
  dot (Leaf.direction r.q) v

def check (r : Rule) :=
  (decide (r.extra = false) || decide (r.base = 2 ∧ r.second = some 20)) &&
  (r.moving.all fun p => p.tag.any r.accept || Expr.positive bounds (r.test p.point)) &&
  (r.fixed.all fun p => p.tag.any r.allowed || Expr.positive bounds (-(r.test p.point))) &&
  Expr.positive bounds (r.leaf.finish - r.leaf.start.getD 0)
end Rule

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem verified : rules.all Rule.check = true := by decide +kernel

end Bloom.Cert.Ref.Sweep.Collapsed
