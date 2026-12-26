import Blooming.EmitPlaneSupport

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList)
open Target (PointQ)
noncomputable section

variable {X Y : Type} {w : X → Word} {v : Y → Word} {a : X → ℚ}
    {n k : X → Nat} {b : ∀ x, Seed (n x)} {p q r : X → Support}
    {u z : X → PointQ}

structure RidgeFast (w : X → Word) (j : X → Ridge) : Prop where
  mass : Q w (fun x => (j x).mass)
  slope : Q w (fun x => (j x).slope)
  start : Q w (fun x => (j x).start)

structure SeedFast (w : X → Word) {n : X → Nat} (b : ∀ x, Seed (n x)) : Prop where
  size : Len w n
  t : Q w (fun x => (b x).t)
  u : Q w (fun x => (b x).u)
  rScale : Q w (fun x => (b x).rScale)
  dScale : Q w (fun x => (b x).dScale)
  sScale : Q w (fun x => (b x).sScale)
  cScale : Q w (fun x => (b x).cScale)
  pMix : Q w (fun x => (b x).pMix)
  rMix : Q w (fun x => (b x).rMix)
  cot : Q w (fun x => (b x).cot)
  csc : Q w (fun x => (b x).csc)
  probe : Vector w (fun x => (b x).probe)
  lower : Q w (fun x => (b x).lower)
  upper : Q w (fun x => (b x).upper)
  axial : Q w (fun x => (b x).axial)
  item : RidgeFast (more w n) (fun x => (b x.1).item x.2)

namespace SeedFast
variable (s : SeedFast w b)

include s

theorem via (f : Y → X) (e : Fast v (fun y => w (f y))) :
    SeedFast v (fun y => b (f y)) := by
  let d y := n (f y)
  let g : Mark d → Mark n := fun y => ⟨f y.1,y.2⟩
  have a : Fast (more v d) (fun y => more w n (g y)) := (e.lift d).pair (idx v d)
  exact ⟨s.size.via f e,s.t.via f e,s.u.via f e,s.rScale.via f e,s.dScale.via f e,
    s.sScale.via f e,s.cScale.via f e,s.pMix.via f e,s.rMix.via f e,s.cot.via f e,s.csc.via f e,
    s.probe.via f e,s.lower.via f e,s.upper.via f e,s.axial.via f e,
    s.item.mass.via g a,s.item.slope.via g a,s.item.start.via g a⟩

theorem S₀ : Vector w (fun x => (b x).S₀) :=
  (Vector.const Support.fixedE).cross
    ⟨(Q.const 36).add ((Q.const 360).mul s.u),Q.const 0,
     (Q.const (-270)).add ((Q.const 4500).mul s.u)⟩

theorem R : Vector w (fun x => (b x).R) := (Vector.const Support.fixedE).scale s.rScale

theorem D : Vector w (fun x => (b x).D) :=
  (s.S₀.cross (Vector.const Support.fixedE)).scale s.dScale

theorem S : Vector w (fun x => (b x).S) := s.S₀.scale s.sScale

theorem κ : Q w (fun x => (b x).κ) := (s.t.mul s.t).mul s.t
theorem η : Q w (fun x => (b x).η) := s.κ.mul s.κ
theorem taper : Q w (fun x => (b x).taper) := s.η.mul s.csc

theorem mixer (z : Q w a) : PlaneFast w (fun x => (b x).mixer (a x)) := by
  have d := (Q.const 1).sub z
  exact ⟨(((Vector.const Support.fixedC.1).scale s.cScale).scale z).add
    ((Vector.const Support.base.1).scale d),(s.η.neg.mul z).mul d⟩

theorem gate : PlaneFast w (fun x => (b x).gate) :=
  ⟨((s.S.scale s.cot).sub s.D).sub (s.R.scale s.taper),(Q.const (-750)).mul s.taper⟩

theorem jump : PlaneFast (more w n) (fun x => (b x.1).jump x.2) := by
  have r := s.R.via Sigma.fst (outer w n)
  have d := s.D.via Sigma.fst (outer w n)
  exact ⟨((r.scale s.item.slope).sub d).scale s.item.mass,
    (s.item.mass.mul s.item.start).mul s.item.slope⟩

theorem strip (d : Len w k) (h : ∀ x, k x ≤ n x) :
    PlaneFast w (fun x => (b x).strip (k x)) := by
  let j : Mark k → Mark n := fun x => ⟨x.1,x.2.castLE (h x.1)⟩
  have e : Fast (more w k) (fun x => more w n (j x)) := Fast.self (more w k)
  have a := PlaneFast.total (j:=fun x i => (b x).jump (i.castLE (h x))) d (s.jump.via j e)
  have q : PlaneFast w (fun x => ((b x).S,(0:ℚ))) := ⟨s.S,Q.const 0⟩
  have eq : (fun x => (b x).strip (k x)) =
      (fun x => ((b x).S,(0:ℚ)) +
        ((List.finRange (k x)).map fun i => (b x).jump (i.castLE (h x))).sum) :=
    funext fun x => Seed.strip_sum _ _ (h x)
  rw [eq]
  exact q.add a

theorem guard : PlaneFast w (fun x => (b x).guard) := by
  have t : PlaneFast w (fun x => ((b x).κ • (b x).R,(b x).κ*830)) :=
    ⟨s.R.scale s.κ,s.κ.mul (Q.const 830)⟩
  exact (s.strip s.size (fun _ => le_rfl)).add t

theorem cap : PlaneFast w (fun x => (b x).row .T) := by
  have a : PlaneFast w (fun x => ((b x).probe,(b x).lower)) := ⟨s.probe,s.lower⟩
  have c : PlaneFast w (fun x => ((b x).probe,(b x).upper)) := ⟨s.probe,s.upper⟩
  have e : PlaneFast w (fun x => ((b x).R,(b x).axial)) := ⟨s.R,s.axial⟩
  have A := PlaneFast.const (w:=w) Support.capSeat
  have C := PlaneFast.const (w:=w) Support.fixedC
  exact PlaneFast.cap (A.meet s.guard a) (A.meet C c) (C.meet s.guard e)

theorem row (u : Trace.Flag) : PlaneFast w (fun x => (b x).row u) := by
  cases u with
  | P => exact s.mixer s.pMix
  | R => exact s.mixer s.rMix
  | E => exact (PlaneFast.const _).add ((PlaneFast.const _).scale (s.η.mul (Q.const _)))
  | G => exact (PlaneFast.const _).add ((PlaneFast.const _).scale s.η)
  | V => exact s.gate
  | T => exact s.cap
  | Q => exact s.strip (Len.const 0) (fun _ => Nat.zero_le _)
  | guard => exact s.guard
  | _ => exact PlaneFast.const _

end SeedFast

end
end Bloom.Plan.EmitPlane
