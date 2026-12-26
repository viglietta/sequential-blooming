import Bloom.TouchChart

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Touch
open Sweep V

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def ca : Key := ⟨6,.c,.a⟩
def ra : Key := ⟨7,.c,.a⟩
def cB : Key := ⟨6,.c,.B⟩
def rB : Key := ⟨7,.c,.B⟩

def planeScore (b : Plane) (x : Pt) := dot b.N x - b.B
def arriveA : Chart :=
  ⟨ca,true,fun x => planeScore c (spinPt .c true stop x),[],[22],[22,23]⟩
def departA : Chart := ⟨ra,true,planeScore c,[22,23],[],[]⟩

def foot (i : Nat) := (fixedPt cB i).point
def g : Pt := cross (foot 1 - foot 0) ⟨0,1,0⟩
def edgeScore (x : Pt) := dot g (x-foot 0)

def deployed (x : Pt) := planeScore B (spinPt .B true 1 x)
def arriving (x : Pt) := 10000 * edgeScore x - deployed x
def departing (x : Pt) := edgeScore x + 1000000000 * deployed x
def arriveB : Chart := ⟨cB,false,arriving,[],[],[4]⟩
def departB : Chart :=
  ⟨rB,false,fun x => departing (spinPt .C false 1 x),[4],[],[]⟩

def edges := (cycle .B).all fun i =>
  decide (i ∈ [0,1]) || Expr.positive bounds (edgeScore (foot i))

theorem arriveA_ok : arriveA.check = true := by decide +kernel
theorem departA_ok : departA.check = true := by decide +kernel
theorem arriveB_ok : arriveB.check = true := by decide +kernel
theorem departB_ok : departB.check = true := by decide +kernel
theorem edges_ok : edges = true := by decide +kernel

end Ref.Touch
end Bloom.Cert
