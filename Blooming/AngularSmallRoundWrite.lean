import Blooming.AngularSmallRoundNorm
import Blooming.EmitPlaneBuild

namespace Bloom.Angular.Fan.Round
open Plan.EmitPlane Spatial Search.Binary.Gen Complexity
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {n : Nat} {b : Seed n} {X : Type} {w : X → Word} {u : X → ℚ} {k : X → Nat}

open Plan Target

theorem seed {a : X → Nat} {y : ∀ i, Seed (a i)}
    (size : Len w a) (p : Len w k)
    (t : Q w (fun x => (y x).t)) (v : Q w (fun x => (y x).u))
    (pMix : Q w (fun x => (y x).pMix))
    (rMix : Q w (fun x => (y x).rMix))
    (cot : Q w (fun x => (y x).cot))
    (csc : Q w (fun x => (y x).csc))
    (probe : EmitPlane.Vector w (fun x => (y x).probe))
    (lower : Q w (fun x => (y x).lower))
    (upper : Q w (fun x => (y x).upper))
    (axial : Q w (fun x => (y x).axial))
    (item : RidgeFast (more w a) (fun x => (y x.1).item x.2)) :
    SeedFast w (fun x => normalize (y x) (k x)) := by
  obtain ⟨r,d,s,c⟩ := scales (y:=y) v p
  exact ⟨size,t,v,r,d,s,c,pMix,rMix,cot,csc,probe,lower,upper,axial,item⟩

theorem write {a : X → Nat} {y : ∀ i, Seed (a i)}
    (z : SeedFast w y) (p : Len w k) :
    Source w (fun i => (normalize (y i) (k i)).planes) :=
  (seed (y:=y) z.size p z.t z.u z.pMix z.rMix z.cot z.csc z.probe z.lower z.upper
    z.axial z.item).emit

theorem precise (b : Seed n) (p : Nat) (h : Near b.u) :
    let a := normalize b (p+60)
    Fine a ∧ |mag (real a.R) - 1| < Scale.dyadic p ∧
    |mag (real a.D) - 1| < Scale.dyadic p ∧ |mag (real a.S) - 1| < Scale.dyadic p ∧
    |mag (real (a.cScale • EmitPlane.Support.fixedC.1)) - 1| < Scale.dyadic p := by
  obtain ⟨r,d,s,c⟩ := all b (p+30+30) h
  have e : Scale.dyadic (p+30) ≤ Scale.dyadic p := by
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right p 30))
  exact ⟨fine (by omega) h,r.precise.trans_le e,d.precise.trans_le e,s.precise.trans_le e,
    c.precise.trans_le e⟩

end
end Bloom.Angular.Fan.Round
