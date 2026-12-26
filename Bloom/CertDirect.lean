import Bloom.CertRelease

namespace Bloom.Cert.Ref.Sweep.Collapsed
open V

def neighbors : List Rule :=
  [⟨⟨0,.Z,.H⟩,5,some 14,false,⟨4000000000000000,-2000000000000002,-1733333333333334⟩⟩,
   ⟨⟨1,.c,.C⟩,6,some 15,false,⟨4000000000000000,2574468085106382,0⟩⟩,
   ⟨⟨2,.b,.B⟩,8,some 10,false,⟨-4000000000000000,3000000000000000,0⟩⟩,
   ⟨⟨3,.d,.D⟩,12,some 13,false,⟨4000000000000000,-2574468085106384,0⟩⟩,
   ⟨⟨4,.E,.B⟩,1,some 18,false,⟨4000000000000000,3000000000000000,0⟩⟩,
   ⟨⟨5,.B,.H⟩,0,some 9,false,⟨4000000000000000,-1000000000000000,0⟩⟩,
   ⟨⟨6,.C,.P⟩,2,some 5,false,⟨4000000000000000,2750976866358427,0⟩⟩,
   ⟨⟨7,.c,.C⟩,6,some 15,false,⟨4000000000000000,2574468085106382,0⟩⟩,
   ⟨⟨8,.P,.H⟩,2,some 5,false,⟨4000000000000000,-2000000000000000,0⟩⟩,
   ⟨⟨9,.T,.C⟩,6,some 23,false,⟨-4000000000000000,-2574468085106384,0⟩⟩,
   ⟨⟨10,.D,.H⟩,9,some 12,false,⟨4000000000000000,-574468085106386,0⟩⟩,
   ⟨⟨11,.A,.H⟩,2,some 7,false,⟨4000000000000000,999999999999998,0⟩⟩,
   ⟨⟨12,.G,.A⟩,19,some 20,false,⟨5000000000000000,3500000000000000,500000000000000⟩⟩,
   ⟨⟨13,.a,.G⟩,3,some 21,false,⟨-4000000000000000,-3000000000000000,0⟩⟩]

namespace Rule

def permit (r : Rule) (i : Nat) := r.allowed i ||
    decide (r.base = 1 ∧ r.second = some 18 ∧ i = 8) ||
    decide (r.base = 3 ∧ r.second = some 21 ∧ i = 1)

def ordinary (r : Rule) (p : Corner) :=
  !(p.tag.any r.permit) || p.tag.any r.allowed

def neighbor (r : Rule) :=
  decide (r.extra = false) && Expr.positive bounds (r.leaf.finish - r.leaf.start.getD 0) &&
  (r.moving.all fun p => p.tag.any r.permit || Expr.positive bounds (r.test p.point)) &&
  (r.fixed.all fun p => p.tag.any r.permit || Expr.positive bounds (-(r.test p.point))) &&
  (r.moving.all r.ordinary || r.fixed.all r.ordinary)

def endpoints (r : Rule) :=
  let f := r.key.hinge
  ((List.range 24).filter (fixes f) |>.map label) =
    [r.base,r.second.getD 24] ∨
  ((List.range 24).filter (fixes f) |>.map label) =
    [r.second.getD 24,r.base]

instance (r : Rule) : Decidable r.endpoints := by unfold endpoints; infer_instance

end Rule

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem neighbors_ok : allPairs.filter direct = neighbors.map Rule.key ∧
    (∀ r ∈ neighbors, r.endpoints) ∧ neighbors.all Rule.neighbor = true := by decide +kernel

end Bloom.Cert.Ref.Sweep.Collapsed
