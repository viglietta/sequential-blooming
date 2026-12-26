import Blooming.LayerSolve
import Blooming.SweepBits

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f g : ∀ x, Face (j x).n} {m : Mode}

theorem exactSpace (m : Mode) (hj : Fast w (fun x => (j x).word)) :
    Can w (fun x => exactSolve (j x).d.packet m (j x).s (j x).i = true) := by
  let n x := (j x).n + 1
  let k (x : Mark n) := n x.1
  let u (x : Mark k) := j x.1.1
  have h := pair_ok (j:=u) (f:=fun x => x.1.2) (g:=fun x => x.2) m
    ((hj.lift n).lift k) ((idx w n).lift k) (idx (more w n) k)
  have s : Len w n := (Job.size hj).add (Len.const 1)
  apply (bounded s (bounded (s.lift n) h)).change
  intro x
  simp only [exactSolve,List.any_eq_true,systems,List.mem_map,mem_raw,clauses]
  constructor
  · rintro ⟨a,b,z,hz,t⟩
    exact ⟨_,⟨_,⟨a,b,_,hz,rfl⟩,rfl⟩,t⟩
  rintro ⟨_,⟨_,⟨a,b,z,hz,rfl⟩,rfl⟩,t⟩
  exact ⟨a,b,z,hz,t⟩

end
end Bloom.Search.RealSpace.Radical.Layer

namespace Bloom.Search.Binary.Turn

theorem localSpace (m : Mode) : LocalSpace m := by
  obtain ⟨L,p,e⟩ := RealSpace.Radical.Layer.exactSpace (j:=id) m (Gen.Fast.self Job.word)
  refine ⟨L,p,?_⟩
  intro n d s i
  rw [agreement]
  exact e ⟨n,d,s,i⟩

theorem member (m : Mode) : Target.Member m := member_bits (localSpace m)
theorem memberAngle (m : Mode) : Angular.Member m := Angular.member (member m)
theorem memberTangent (m : Mode) : Plan.Member m := Plan.member (member m)

theorem complete_angle (g : Angular.Numerical) : Angular.Goal ∧ Target.Goal :=
  complete_bits g localSpace

theorem complete_tangent (g : Plan.Numerical) : Plan.Goal ∧ Target.Goal :=
  ⟨fun m => ⟨memberTangent m,Plan.hard_numeric g m⟩,
   fun m => ⟨member m,Plan.bare (Plan.transfer g) m⟩⟩

end Bloom.Search.Binary.Turn
