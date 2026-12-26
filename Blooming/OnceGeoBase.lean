import Blooming.OnceLogic
import Blooming.CornerAngle
import Blooming.EmitPlaneWords

namespace Bloom.OnceGeo
open Compact Compact.Emit
open Search.Binary.Gen
noncomputable section

def Active (v : Fixed) : Prop :=
  (List.ofFn v.a).take 1 = [true] ∧ (List.ofFn v.b).take 2 = [false,true]

instance (v : Fixed) : Decidable (Active v) := by unfold Active; infer_instance

theorem wide {v : Fixed} (h : Active v) : 2 ≤ v.m := by
  have e := congrArg List.length h.2
  simp at e
  omega

def ix (v : Fixed) : Fin (v.m+2) :=
  if h : Active v then ⟨2, by have := wide h; omega⟩ else Compact.first v.m

def iy (v : Fixed) : Fin (v.m+2) :=
  if h : Active v then ⟨3, by have := wide h; omega⟩ else Compact.second v.m

def swap (v : Fixed) := Once.retarget (register v) (ix v) (iy v)

theorem bounds (v : Fixed) : Logic.Bounds (swap v) :=
  Once.bounds (Emit.graph v).bounds _ _

theorem indices (v : Fixed) :
    start v.a (ix v) = true ∧ stop v.b (ix v) = false ∧ stop v.b (iy v) = true := by
  cases v with
  | mk m G a b ha hb =>
    unfold ix iy
    split
    · rename_i h
      cases m with
      | zero => have w := wide h; simp at w
      | succ m =>
        cases m with
        | zero => have w := wide h; simp at w
        | succ k =>
          simp only [Active, List.ofFn_succ, List.take_succ_cons, List.take_zero, List.cons.injEq,
            and_true] at h
          exact h
    · exact ⟨rfl,rfl,rfl⟩

theorem ready (v : Fixed) :
    Spare.Prepared (swap v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b) := by
  have p := Angular.ready v
  obtain ⟨_,s,d⟩ := indices v
  have u : stop v.b (swap v).second = true := d
  have ex : Logic.Exit (swap v)
      (Logic.put true (stop v.b) (stop v.b) (finalBits v.G v.a v.b)) := by
    apply (Logic.exit_iff (bounds v) _).mpr
    exact ⟨rfl,Logic.imb_encode _,Logic.imb_encode _,p.exactLoop,by simp [Logic.put,Logic.encode,u]⟩
  refine ⟨s,d,p.exactLoop,p.off,p.enough,p.room,p.excess,⟨?_,Logic.exit_ordinary ex,p.clear.2.2⟩,ex⟩
  exact (Logic.ordinary_iff (bounds v) _).mpr ((Logic.ordinary_iff (Emit.graph v).bounds _).mp p.clear.1)

theorem witnesses (v : Fixed) :
    (∃ x, Logic.Entry (swap v) x) ∧ ∃ y, Logic.Exit (swap v) y := by
  obtain ⟨a,e⟩ := (Emit.graph v).witness (Emit.graph v).source
  have t : start v.a (swap v).first = true := (indices v).1
  exact ⟨⟨Logic.put false (start v.a) (start v.a) a,(Logic.entry_iff (bounds v) _).mpr
    ⟨rfl,Logic.imb_encode _,Logic.imb_encode _,e,by simp [Logic.put,Logic.encode,t]⟩⟩,
    _,(ready v).exit⟩

theorem active_time : Bit encode (fun v => decide (Active v)) := by
  have a := (raw_left.take (Len.const 1)).eq (Fast.const [true])
  have b := (raw_right.take (Len.const 2)).eq (Fast.const [false,true])
  apply Fast.change (a.branch b (Fast.const [false]))
  intro d
  by_cases h : (List.ofFn d.a).take 1 = [true] <;> simp [Active,h]

open Plan.EmitPlane.Instrument
def wx {d : Fixed} (s : Plan.EmitPlane.Instrument.Site d) :=
  decide (s = .X (ix d,true))
def wy {d : Fixed} (s : Plan.EmitPlane.Instrument.Site d) :=
  decide (s = .Y (iy d,true))

theorem xword : Fast encode (fun v => name (n:=v.G.length) (Compact.X (ix v,true))) := by
  apply Fast.change (active_time.branch (Fast.const [false,true,true,true]) (Fast.const [false,true]))
  intro v
  by_cases h : Active v
  · rw [ite_eq_left (decide_eq_true h),ix,dite_eq_left h];rfl
  · rw [ite_eq_right (by simp [h]),ix,dite_eq_right h];rfl

theorem yword : Fast encode (fun v => name (n:=v.G.length) (Compact.Y (iy v,true))) := by
  apply Fast.change (active_time.branch (Fast.const [true,false,true,true,true,true]) (Fast.const [true,false,true,true]))
  intro v
  by_cases h : Active v
  · rw [ite_eq_left (decide_eq_true h),iy,dite_eq_left h];rfl
  · rw [ite_eq_right (by simp [h]),iy,dite_eq_right h];rfl

theorem x_time : Bit input (fun x => wx (d:=x.1) (atSite x)) := by
  apply Fast.change (tag_time.eq (xword.lift size))
  intro x
  dsimp only
  cases atSite x with
  | z => rfl
  | _ => simp [Plan.EmitPlane.Instrument.tag,wx,unique_name.eq_iff,Compact.X]

theorem y_time : Bit input (fun x => wy (d:=x.1) (atSite x)) := by
  apply Fast.change (tag_time.eq (yword.lift size))
  intro x
  dsimp only
  cases atSite x with
  | z => rfl
  | _ => simp [Plan.EmitPlane.Instrument.tag,wy,unique_name.eq_iff,Compact.Y]

end
end Bloom.OnceGeo
