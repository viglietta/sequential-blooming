import Blooming.CornerApproachDispatch
import Blooming.CornerFinishShadow
import Blooming.CornerApproachFirst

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
open Chain

theorem quietC (x : Sample) : Quiet x .C := by
  intro y h
  have l : dot (Target.real EmitPlane.Support.fixedC.1) Start.H < 0 := by
    norm_num [Target.real,EmitPlane.Support.fixedC,Start.H,dot]
  have r : dot (Target.real EmitPlane.Support.fixedC.1) (dir Start.z + Start.H) < 0 := by
    have t : dot (Target.real EmitPlane.Support.fixedC.1) Start.z = 0 := by
      norm_num [Target.real,EmitPlane.Support.fixedC,Start.z,dot]
    rw [dot_plus,dir,dot_right,t,mul_zero,zero_add]
    exact l
  have b := h.1 (number (n:=N x) Pattern.H)
  rw [(Start.base x).1,(Start.base x).2] at b
  have a := h.1 (x.specimen.index .C).succ
  apply sub_nonpos.mp
  erw [Chain.root,Start.chordZ (x:=x) h,dot_plus,dot_right]
  have q := sub_nonpos.mpr a
  rw [Chain.root] at q
  rw [mul_add]
  exact add_nonpos q (mul_nonpos_of_nonneg_of_nonpos (x.valid.signs.factor_pos _).le
    (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr b) r.le))

theorem quietR (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Quiet (X i) .R := by
  obtain ⟨k,p,w,_⟩ := h.sum (j:=.R) (.inr rfl)
  have c : Tendsto (fun _ => Start.H) ℱ (𝓝 Start.H) := tendsto_const_nhds
  filter_upwards [(tend_dot w c).eventually (gt_mem_nhds
    (show dot (k • U v .P) Start.H < 0 by rw [dot_left]; exact mul_neg_of_pos_of_neg p (angles box).2))] with i o y hy
  exact invisible (.inr rfl) o hy

theorem carryR (o : Order x) {p : ClockAt x} (q : Fixed x σ p)
    (a : σ .P = false) (b : σ .C = true)
    {y : (body x).Point} (e : mark x y = some .C ∨ mark x y = some .R) :
    Lifted x p .R y := by
  rcases e with m|m
  · have f : y.face = (idxC x).succ := eq_face .C (by decide) m
    obtain ⟨d,g⟩ := Chain.carryC o (y:=y.p) (f ▸ y.mem)
    refine ⟨(body x).lift (idxC x) y.p,d,by rw [parentR];exact g,fun t => ?_⟩
    refine (move q .C (by decide) (by decide) m .R t).trans ?_
    simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,
      show pulse σ .R t.val .P = 0 by simp [pulse,a],
      show pulse σ .R t.val .R = t.val from rfl,
      show pulse σ .R t.val .C = 1 by simp [pulse,b],Hinge.initial]
    rfl
  exact ready q (by decide) (by decide) m (.inr ⟨.P,a,by decide,rfl⟩)

theorem carryC {p : ClockAt x} (q : Fixed x σ p)
    (a : σ .P = false) (b : σ .R = false)
    {y : (body x).Point} (m : mark x y = some .C) : Lifted x p .C y := by
  have f : y.face = (idxC x).succ := eq_face .C (by decide) m
  refine ⟨y.p,f ▸ y.mem.2,y.mem.1 _,fun t => ?_⟩
  refine (move q .C (by decide) (by decide) m .C t).trans ?_
  simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,
    show pulse σ .C t.val .P = 0 by simp [pulse,a],
    show pulse σ .C t.val .R = 0 by simp [pulse,b],
    show pulse σ .C t.val .C = t.val from rfl,Hinge.initial]
  rfl

end Transit
end Finish
end
end Bloom.Plan.MeshCert
