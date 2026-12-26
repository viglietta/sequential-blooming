import Blooming.CornerApproachNear
import Blooming.CornerExitWall
import Blooming.CornerFinishT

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

namespace Transit.GateV
open Spatial.Panel (place place_step place_inj)
open Spatial.Panel.Strip (wall base launch)
variable {p : ClockAt x}

theorem open_q (s : Fixed x state p) (t : Time) :
    put p (x.specimen.index .V) t (launch (N x)) = time.finish := by
  change put p (x.specimen.index .V) t (x.specimen.index .Q) = _
  have z : x.specimen.index .Q ≠ x.specimen.index .V := by simp [Data.index]
  simp only [put]
  split
  · contradiction
  exact s .Q

theorem still_t (s : Fixed x state p) {z : (body x).Point} (hz : mark x z = some .T)
    (t : Time) : loc p (x.specimen.index .V) z t =
      place (body x) (put p (x.specimen.index .V) t) (wall (N x)) z.p := by
  have f : z.face = (PostT.head x).succ := eq_face .T (by decide) hz
  have e : put p (x.specimen.index .V) t (PostT.head x) = time.start := by
    have k : x.specimen.index .T ≠ x.specimen.index .V := by simp [Data.index]
    simp only [PostT.head,put]
    split
    · contradiction
    exact s .T
  change place (body x) (put p (x.specimen.index .V) t) z.face _ = _
  erw [f,place_step,PostT.faceC,e,show time.start.val = 0 from rfl,Hinge.initial]

theorem near_t (s : Fixed x state p) {a : Panel.Strip (body x)} (o : a.OpenSide)
    (m : More x) : Separate x p .V (some .Q,some .T) := by
  intro y z hy hz _ still t _ hit
  by_cases b : face (n:=N x) y.face = Pattern.W
  · have h : y.face ≠ base (N x) := by
      intro e
      rw [e,base,Panel.atF,Pattern.face_number] at b
      cases b
    obtain ⟨u,e,v⟩ := o.above (PostT.fan_member hy) h y.mem _ (open_q s t)
    rw [←stationary _ _ still t,still_t s hz t] at hit
    have j : u = z.p := place_inj _ _ _ (e.symm.trans hit)
    rw [j] at v
    exact v.not_ge (z.mem.1 _)
  exact m.1 p s y z ⟨hy,by simp [b]⟩ hz still t hit

theorem cleared (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, (∃ a : Panel.Strip (body (X i)), a.OpenSide) →
      ∀ p, Fixed (X i) state p → TipsAt (X i) p .V → Safe (X i) p .V := by
  filter_upwards [Realize.members hints (fun u i => real u (X i) state .V)
      (fun u t => transfer u h box (by decide) (verified u t)),
    short h box (by decide) (by decide) smallTests.2.2, more h box]
      with i l a m openSide p q tips
  obtain ⟨u,o⟩ := openSide
  apply reduce q (by decide) l
  intro k r
  have tests : ∀ k ∈ residual hints .V, k = (some .Q,some .T) ∨ k = (some .Q,some .C) ∨
      k = (some .Q,some .Z) ∨ (k.1 = some .Q ∧ (k.2 = some .a ∨ k.2 = some .B)) :=
    by decide +kernel
  rcases tests k r with rfl|rfl|rfl|⟨w,f⟩
  · exact near_t q o m
  · intro y z hy hz mov still t pos
    have op : p (launch (N (X i))) = time.finish := q .Q
    exact Wall.clear o op (PostT.fan_member hy) (eq_face .C (by decide) hz) mov still t pos
  · intro y z hy hz _ still t _
    by_cases b : face (n:=N (X i)) y.face = Pattern.W
    · exact m.2.2 p q y z ⟨hy,by simp [b]⟩ hz still t
    exact m.2.1 p q y z ⟨hy,by simp [b]⟩ hz still t
  have g : k = (some .Q,k.2) := Prod.ext w rfl
  rw [g]
  exact remote a q tips f

end Transit.GateV
end Finish
end
end Bloom.Plan.MeshCert
