import Blooming.PanelAround
import Blooming.PanelShelter
import Blooming.PanelPickup
import Blooming.AngularSmallRoundLower

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

abbrev endHinge (n : Nat) := idx (n:=n) (.inl .T)
abbrev endFace (n : Nat) := number (n:=n) (label .T)

theorem OpenSide.no_end (w : a.OpenSide) {p q : d.Point}
    (m : member p.face) (off : p.face ≠ base n)
    (op : s (launch n) = time.finish) (stay : s (endHinge n) = time.start)
    (side : q.face = endFace n) : ¬ d.motion.Touch s p q := by
  obtain ⟨z,h,t⟩ := w.above m off p.mem s op
  intro u
  have e : place d s p.face p.p = place d s (endHinge n).succ q.p :=
    (show place d s p.face p.p = place d s q.face q.p from u).trans
      (congrArg (fun f => place d s f q.p) side)
  rw [h,place_step,stay,show time.start.val = 0 from rfl,Hinge.initial,
    a.tree,endHinge,tree_parent] at e
  have k : z = q.p := place_inj d s (wall n) e
  rw [k] at t
  exact t.not_ge (q.mem.1 _)

def Other (d : Solid (n+16)) (s : Fin (n+16) → Time) :=
  ∀ p q : d.Point, member p.face → p.face ≠ base n →
    exterior q.face → q.face ≠ endFace n → ¬ d.motion.Touch s p q

theorem OpenSide.rest (w : a.OpenSide)
    (op : s (launch n) = time.finish) (stay : s (endHinge n) = time.start)
    (h : Other d s) : Far d s := by
  intro p q m e a
  by_cases k : q.face = endFace n
  · exact w.no_end m e op stay k
  exact h p q m e a k

end
end Bloom.Spatial.Panel.Strip
namespace Bloom.Plan.EmitPlane.Instrument
open Compact.Emit Angular.Fan Spatial
noncomputable section
variable {v : Fixed} {c : ℚ} {p : Probe} {s : Seed (size v)}

open Angular.Fan.Round
variable {d : Setup} {h : ℚ}

theorem align_shelter (hc : 0 < c) (one : c ≤ 1/4096)
    (e : Near d.u) (a : Angle h) (t : Triangle d.triangle)
    (u : (build c v (align c v d h)).planes.Positive) :
    ∃ f : Panel.Strip u.body, f.OpenSide := by
  have z := align_range c v e a t
  have profile := z.fan hc one v
  have i := z.fine c v
  obtain ⟨p,q⟩ := align_taper hc one v e a
  exact profile.shelter i
    (true_order hc (one.trans (by norm_num)) z.triangle (fun _ => rfl) profile i)
    p q (align_cot c v e a) u

theorem align_load (hc : 0 < c) (one : c ≤ 1/4096)
    (e : Near d.u) (a : Angle h) (t : Triangle d.triangle)
    (u : (build c v (align c v d h)).planes.Positive) :
    Route.Free (register v) u.body.motion.Strict Route.read := by
  obtain ⟨p,q⟩ := align_taper hc one v e a
  exact (align_range c v e a t).load hc one p q u

end
end Bloom.Plan.EmitPlane.Instrument
