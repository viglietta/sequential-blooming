import Blooming.CornerLegacyGuard

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (transport_add transport_smul transport_sub)
variable {k : Fin 30}

open Raw (qdot)
open EmitPlane.Support (cap meet capSeat fixedC)
open Planes (wedge)

def OnR (s : EmitPlane.Support) (x : PointQ) := qdot s.1 x = s.2

theorem scalar (x y : PointQ) (a : ℚ) : qdot (a • x) y = a * qdot x y := by
  simp [qdot];ring

theorem cap_on (x y z : PointQ) :
    OnR (cap x y z) x ∧ OnR (cap x y z) y ∧ OnR (cap x y z) z := by
  have h : qdot (wedge (y-x) (z-x)) y = qdot (wedge (y-x) (z-x)) x := by
    simp [qdot,wedge];ring
  have t : qdot (wedge (y-x) (z-x)) z = qdot (wedge (y-x) (z-x)) x := by
    simp [qdot,wedge];ring
  simp only [OnR,cap,scalar,h,t,and_self]

theorem meet_on {a b c : EmitPlane.Support} (h : meet a b c ≠ 0) :
    OnR a (meet a b c) ∧ OnR b (meet a b c) ∧ OnR c (meet a b c) := by
  let n := qdot a.1 (wedge b.1 c.1)
  have q : qdot a.1 (wedge b.1 c.1) ≠ 0 := by
    intro e
    apply h
    rw [EmitPlane.Support.meet,e,inv_zero,zero_smul]
  have g (x y : PointQ) (k : ℚ) : qdot x (k • y) = k * qdot x y := by simp [qdot];ring
  have left (u v w : PointQ) (x y z : ℚ) :
      qdot u (x • wedge v w + y • wedge w u + z • wedge u v) =
        qdot u (wedge v w) * x := by simp [qdot,wedge];ring
  have move (u v w : PointQ) : qdot v (wedge w u) = qdot u (wedge v w) := by
    simp [qdot,wedge];ring
  have cycle (u v w : PointQ) : u+v+w = v+w+u := by abel
  simp only [OnR,EmitPlane.Support.meet,g]
  refine ⟨?_,?_,?_⟩
  · rw [left,inv_mul_cancel_left₀ q]
  · rw [cycle,left,move a.1,inv_mul_cancel_left₀ q]
  · rw [cycle,cycle,left,move b.1,move a.1,inv_mul_cancel_left₀ q]

theorem cap_live (x : Sample) {p : PointQ} (q : OnR (x.seed.row .T) p) : p ≠ 0 := by
  intro e
  subst p
  have z := x.valid.signs.slack _ (core_mem _ 0) (Pattern.label .T)
    (by simp [core,Pattern.fixed,corners,Pattern.label])
  change qdot (x.seed.row .T).1 _ < (x.seed.row .T).2 at z
  let a := x.seed.tipA
  let u := wedge (x.seed.tipC - a) (x.seed.tipE - a)
  change qdot (qdot u a • u) 0 = qdot u a * qdot u a at q
  change qdot (qdot u a • u) _ < qdot u a * qdot u a at z
  have k (p : PointQ) : qdot p 0 = 0 := by simp [qdot]
  rw [k] at q
  have h := (mul_eq_zero.mp q.symm).elim id id
  rw [h,scalar] at z
  simp at z

theorem at_cap (x : Sample) (p : PointQ) (l : Fin 30)
    (g : ∀ u ∈ corners (core _ l), OnR (x.seed.half u) p) :
    x.ptAt l.val = real p := by
  have m := x.seed.planes.cramer (x.valid.nonzero (core_mem _ l)) (p:=p) g
  change real (x.seed.planes.point (core _ ⟨l.val%30,_⟩)) = _
  simp only [Nat.mod_eq_of_lt l.isLt]
  exact congrArg real m

theorem cap_points (x : Sample) :
    dot (real x.seed.probe) (x.ptAt 22) = (x.seed.lower:ℝ) ∧
    dot (real x.seed.probe) (x.ptAt 23) = (x.seed.upper:ℝ) ∧
    dot x.axes.R (x.ptAt 6) = (x.seed.axial:ℝ) := by
  obtain ⟨l,r,e⟩ := cap_on x.seed.tipA x.seed.tipC x.seed.tipE
  obtain ⟨l₁,l₂,l₃⟩ := meet_on (a:=capSeat) (b:=x.seed.guard)
    (c:=(x.seed.probe,x.seed.lower)) (cap_live x l)
  obtain ⟨r₁,r₂,r₃⟩ := meet_on (a:=capSeat) (b:=fixedC)
    (c:=(x.seed.probe,x.seed.upper)) (cap_live x r)
  obtain ⟨e₁,e₂,e₃⟩ := meet_on (a:=fixedC) (b:=x.seed.guard)
    (c:=(x.seed.R,x.seed.axial)) (cap_live x e)
  have a : x.ptAt 22 = real x.seed.tipA := by
    apply at_cap x _ 22
    intro u m
    simp only [core,Pattern.fixed,corners,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact l₂
    · exact l₁
    · exact l
  have b : x.ptAt 23 = real x.seed.tipC := by
    apply at_cap x _ 23
    intro u m
    simp only [core,Pattern.fixed,corners,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact r₂
    · exact r₁
    · exact r
  have c : x.ptAt 6 = real x.seed.tipE := by
    apply at_cap x _ 6
    intro u m
    simp only [core,Pattern.fixed,corners,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact e₁
    · exact e₂
    · exact e
  rw [a,b,c,show x.axes.R = real x.seed.R from rfl,←Raw.cast_dot,←Raw.cast_dot,←Raw.cast_dot]
  exact ⟨congrArg (fun t : ℚ => (t:ℝ)) l₃,congrArg (fun t : ℚ => (t:ℝ)) r₃,
    congrArg (fun t : ℚ => (t:ℝ)) e₃⟩

end Past
end
end Bloom.Plan.MeshCert
