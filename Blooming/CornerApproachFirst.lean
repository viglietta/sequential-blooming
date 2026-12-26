import Blooming.CornerApproachTransit
import Blooming.CornerApproachBands
import Blooming.CornerFinishFacing

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Transit
variable {p : ClockAt x}

theorem move {y : (body x).Point} (q : Fixed x σ p)
    (k : Flag) (h : k ≠ .Q) (g : k ≠ .guard) (m : mark x y = some k)
    (j : Flag) (t : Time) :
    loc p (x.specimen.index j) y t =
      x.specimen.follow (pulse σ j t.val) (fixedRoute k) y.p := by
  change (body x).world _ y.face y.p = _
  rw [eq_face k h m]
  exact x.specimen.on_route _ _ (clocked q j t) k g _

def FreeRoute (σ : Trace.Settings) (j : Flag) :=
  fixedRoute j = [j] ∨ ∃ k, σ k = false ∧ k ≠ j ∧ fixedRoute j = [k,j]

theorem ready {y : (body x).Point} (q : Fixed x σ p) (e : j ≠ .Q) (r : j ≠ .guard)
    (a : mark x y = some j) (u : FreeRoute σ j) : Lifted x p j y := by
  have f : y.face = (x.specimen.index j).succ := eq_face _ e a
  refine ⟨y.p,f ▸ y.mem.2,y.mem.1 _,fun t => (move q j e r a j t).trans ?_⟩
  rcases u with l|⟨k,s,n,l⟩
  · rw [l]
    simp [Data.follow,Data.actual,pulse]
    rfl
  rw [l]
  simp [Data.follow,Data.actual,pulse,n,s,Hinge.initial]
  rfl

def Enough (σ : Trace.Settings) (j : Flag) (l : List Band) :=
  ∀ b ∈ labels, j ∈ steps b → ∀ c ∈ labels, j ∉ steps c →
      settled l (b,c) = true ∨ early σ c = true

theorem single (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {l : List Band} (good : ∀ u ∈ l, u.passed σ j = true)
    (ok : Enough σ j l) (alone : ∀ b ∈ labels, j ∈ steps b → b = some j)
    (op : FreeRoute σ j) (e : j ≠ .Q) (g : j ≠ .guard) :
    ∀ᶠ i in ℱ, Away (X i) σ j := by
  filter_upwards [Realize.members l (fun u i => real u (X i) σ j)
    (fun u z => transfer u h box g (good u z))] with i b
  apply account g b ok
  exact fun _ q y t => ready q e g (alone _ (all_marks _ y) t) op

theorem three (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Away (X i) SmallB.state .b ∧ Away (X i) SmallD.state .d ∧
      Away (X i) East.state .E := by
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · exact single h box SmallB.verified (by unfold Enough;decide +kernel) (by decide +kernel)
      (.inr ⟨.B,rfl,by decide,rfl⟩) (by decide) (by decide)
  · exact single h box SmallD.verified (by unfold Enough;decide +kernel) (by decide +kernel)
      (.inr ⟨.D,rfl,by decide,rfl⟩) (by decide) (by decide)
  exact single h box East.verified (by unfold Enough;decide +kernel) (by decide +kernel)
    (.inr ⟨.B,rfl,by decide,rfl⟩) (by decide) (by decide)

def ClearBottom (x : Sample) (j : Flag) :=
  dot Start.H ((body x).plane (x.specimen.index j).succ +
    (body x).plane (x.specimen.index .B).succ) < 0

theorem above (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ClearBottom (X i) .b ∧ ClearBottom (X i) .E := by
  have t := (h.legacy box).corners
  have H : Tendsto (fun _ => Start.H) ℱ (𝓝 Start.H) := tendsto_const_nhds
  have z := t.normal box (f:=.B) (by decide)
  have check (j : Cert.Ref.Face)
      (q : Cert.Expr.positive bounds (-Cert.V.dot Start.hh
        (Cert.Ref.unit (Cert.Ref.plane j).N + Cert.Ref.unit Cert.Ref.B.N)) = true) :
      dot Start.H (U v j + U v .B) < 0 := by
    rw [← Start.hh_eval v,Cert.Ref.Panel.U,Cert.Ref.Panel.U,←Cert.Ref.Panel.add_pt]
    exact neg_pos.mp (Cert.Expr.pos Cert.realRoot box q)
  exact Eventually.and
    ((tend_dot H ((t.normal box (f:=.b) (by decide)).add z)).eventually
      (gt_mem_nhds (check .b (by decide +kernel))))
    ((tend_dot H ((t.normal box (f:=.E) (by decide)).add z)).eventually
      (gt_mem_nhds (check .E (by decide +kernel))))

end Transit
end Finish
end
end Bloom.Plan.MeshCert
