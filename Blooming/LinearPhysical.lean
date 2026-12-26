import Blooming.LinearRoute
import Blooming.LinearSetup

namespace Bloom.Compact.Linear.Physical
open Logic Pattern Route
open Bloom.Trace (Flag Settings)
open Target (fee)
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

open Spatial
variable {d : Solid (N t+16)} {r k : Nat}

theorem simulate (f : Forward t d.motion.Strict)
    {x y : State m A} (p : Steps t x y r k) :
    Trace (Motion.Arc d.motion.Strict) (fee (coord t .z))
      (Route.set t work x) (Route.set t work y) r k := by
  induction p with
  | stay => exact .stay _
  | @step i j l _ _ e _ ih =>
    have w := Trace.single (fee:=fee (coord t .z)) ((deployment t f).move i j e)
    have eq : fee (coord t .z) ((deployment t f).atWork i) ((deployment t f).atWork j) =
        toll i j := by
      change Bloom.Trace.meter (view t) toll (write t ⟨work,i⟩) (write t ⟨work,j⟩) = _
      simp only [Bloom.Trace.meter,view_write]
    rw [eq] at w
    exact w.trans ih

theorem realize (b : Bounds t) (f : Forward t d.motion.Strict) {x y : State m A}
    (ex : Entry t x) (ey : Exit t y) (p : Steps t x y r k) :
    Trace (Motion.Arc d.motion.Strict) (fee (coord t .z))
      (folded _) (flat _) (before t x + after t y + 16 + r) k := by
  have a := load t f ex ((entry_iff b x).mp ex).1
  have c := unload t f ey ((exit_iff b y).mp ey).1
  rw [show before t x + after t y + 16 + r =
    (pre.length + before t x + arrive.length) + r + (depart.length + after t y + post.length)
    by simp [pre,arrive,depart,post];omega]
  simpa only [Nat.zero_add,Nat.add_zero] using (a.trans (simulate t f p)).trans c

variable {l : Nat}
theorem weaker {s f : Pose l} {d : Solid l} {w : Pose l → Pose l → Nat}
    (p : Trace (Motion.Arc d.motion.Strict) w s f r k)
    (safe : d.motion.Clear (time.rest s)) :
    Trace (Motion.Arc d.motion.Weak) w s f r k := by
  induction p with
  | stay => exact .stay _
  | step e _ ih =>
    obtain ⟨i,rfl,ok⟩ := e
    have u := d.motion.step_clear ok safe
    have last := u d.motion.clock.finish
    rw [Clock.endpoint] at last
    exact .step ⟨i,rfl,u⟩ (ih last)

end Bloom.Compact.Linear.Physical
