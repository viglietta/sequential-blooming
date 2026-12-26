import Blooming.DetourQuiet
import Blooming.DetourGap

namespace Bloom.Signed.Detour.Physical
open Logic Pattern Route
open Trace (Flag Settings)
open Target (fee)
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

open Spatial
variable {d : Solid (N t+16)} {r : Nat}

def cost (r : Nat) := N t + 24 + (r+2)*Estimate.unit t + (N t + 24)

theorem selector (b : Bounds t) (h : Forward t d.motion.Strict)
    (p : FeasibleCount t r) :
    Count (Motion.Arc d.motion.Strict) (fee (coord t .z)) (folded _) (flat _) r := by
  obtain ⟨x,y,ex,path,ey⟩ := p
  have a := entry t h ex ((entry_iff b x).mp ex).1
  have c := exit t h ey ((exit_iff b y).mp ey).1
  have lift {i j : State m A} {l : Nat} (w : Count (Edit t) toll i j l) :
      Count (Motion.Arc d.motion.Strict) (fee (coord t .z))
        (Route.set t work i) (Route.set t work j) l := by
    induction w with
    | stay => exact .stay _
    | @step i j k l e _ ih =>
      have w := (Count.single (w:=fee (coord t .z)) ((deployment t h).move i j e))
      have eq : fee (coord t .z) ((deployment t h).atWork i) ((deployment t h).atWork j) =
          toll i j := by
        change Trace.meter (view t) toll (write t ⟨work,i⟩) (write t ⟨work,j⟩) = _
        simp only [Trace.meter,view_write]
      rw [eq] at w
      exact w.trans ih
  simpa only [Nat.zero_add,Nat.add_zero] using (a.1.trans (lift path)).trans c.1

theorem total {adj : Word m → Word m → Prop} {s f : Word m}
    (g : Graph t adj s f) (h : Forward t d.motion.Strict)
    (p : Count adj (fun _ _ => 1) s f r) :
    Runs (Motion.Arc d.motion.Strict) (folded _) (flat _) (cost t r) := by
  obtain ⟨x,y,ex,⟨l,path,le⟩,ey⟩ := Estimate.bounded g p
  have a := entry t h ex ((entry_iff g.bounds x).mp ex).1
  have c := exit t h ey ((exit_iff g.bounds y).mp ey).1
  have lift {i j : State m A} {w : Nat} (u : Count (Edit t) (fun _ _ => 1) i j w) :
      Count (Motion.Arc d.motion.Strict) (fun _ _ => 1)
        (Route.set t work i) (Route.set t work j) w := by
    induction u with
    | stay => exact .stay _
    | step e _ ih => exact .step ((deployment t h).move _ _ e) ih
  exact (a.2.trans ⟨l,lift path,le⟩).trans c.2

theorem lower {adj : Word m → Word m → Prop} {s f : Word m}
    (g : Graph t adj s f) {rates : Reading.Rates} {q : Sites t → ℝ}
    (block : Reading.Evidence t rates d.motion.Weak q)
    (p : Count (Motion.Arc d.motion.Weak) (fee (coord t .z)) (folded _) (flat _) r) :
    ∃ j, Count adj (fun _ _ => 1) s f j ∧ j ≤ r :=
  (Reading.barriers g.bounds block).turns g p

variable {l : Nat}
theorem weaker {s f : Pose l} {d : Solid l} {w : Pose l → Pose l → Nat}
    (p : Count (Motion.Arc d.motion.Strict) w s f r)
    (safe : d.motion.Clear (time.rest s)) :
    Count (Motion.Arc d.motion.Weak) w s f r := by
  induction p with
  | stay => exact .stay _
  | step e _ ih =>
    obtain ⟨i,rfl,ok⟩ := e
    have u := d.motion.step_clear ok safe
    have after := u d.motion.clock.finish
    rw [Clock.endpoint] at after
    exact .step ⟨i,rfl,u⟩ (ih after)

theorem compare {s f : Pose l} {L : Pose l → Fin l → Prop} (i : Fin l)
    (p : Count (Motion.Arc L) (fun _ _ => 1) s f r) :
    ∃ j, Count (Motion.Arc L) (fee i) s f j ∧ j ≤ r := by
  induction p with
  | stay => exact ⟨0,.stay _,Nat.le_refl _⟩
  | @step a b c k e _ ih =>
    obtain ⟨_,w,l⟩ := ih
    have le : fee i a b ≤ 1 := by unfold fee; split <;> omega
    exact ⟨_,.step e w,Nat.add_le_add le l⟩

theorem parity {s f : Pose l} {L : Pose l → Fin l → Prop} (i : Fin l)
    (p : Count (Motion.Arc L) (fee i) s f r) :
    ((s i).toNat + r)%2 = (f i).toNat := by
  induction p with
  | stay x => cases x i <;> rfl
  | @step a b c k e _ ih =>
    cases x : a i <;> cases y : b i <;> simp [fee,x,y] at ih ⊢ <;> omega

end Bloom.Signed.Detour.Physical
