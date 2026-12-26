import Blooming.PlanCompact
import Blooming.LinearLower
import Blooming.LinearPhysical
import Blooming.LinearLoad

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

open SingleCut.Marked (valid)
open Spatial Search
variable (G : Net m) (a b : Word m)
variable {s : Solid (hinges G a b)} {c d D : Nat}

def booked := Physical.before (test G a b) (entry G a b) +
    Physical.after (test G a b) (exit G a b)

theorem booking : booked G a b + 4*m + 41 < 2*hinges G a b := by
  unfold booked entry exit loop hinges N
  rw [Physical.load_cost,Physical.unload_cost]
  have := diff_limit (test G a b).as (fun _ => true) (canonical G a b (start a) (start a))
  have := diff_limit (test G a b).as (fun _ => false) (canonical G a b (stop b) (stop b))
  omega

abbrev Schedule (s : Solid (hinges G a b)) (mode : Mode) :=
  Trace (Motion.Arc (legal s mode)) (Target.fee (selector G a b)) (folded _) (flat _)

def Turns (s : Solid (hinges G a b)) (mode : Mode) (l : Nat) :=
  Count (Motion.Arc (legal s mode)) (fun _ _ => 1) (folded _) (flat _) l

theorem exact_cost (ha : valid G a) (hb : valid G b)
    (fw : Route.Forward (test G a b) s.motion.Strict)
    (mode : Mode) (p : Path G a b d c) :
    Schedule G a b s mode (booked G a b + c + 4*m + 41 - d%2) (d+3-d%2) := by
  obtain ⟨ex,ey⟩ := endpoints G a b ha hb
  have h := Physical.realize _ (graph G a b ha hb).bounds fw ex ey (route G a b ha hb p)
  rw [show booked G a b + c + 4*m + 41 - d%2 = booked G a b + 16 + (c+4*m+25-d%2) by omega]
  cases mode
  · exact h
  · exact Physical.weaker h s.safe

theorem upper_bound (ha : valid G a) (hb : valid G b)
    (fw : Route.Forward (test G a b) s.motion.Strict) (mode : Mode)
    (sp : Sparse G D) (p : Count (reversal G) (fun _ _ => 1) a b d) :
    ∃ l, Schedule G a b s mode l (d+3-d%2) ∧ l < 2*hinges G a b + (14+4*D)*d := by
  obtain ⟨c,w,le⟩ := price_path G sp p
  have := booking G a b
  exact ⟨_, exact_cost G a b ha hb fw mode w, by omega⟩

theorem lower_bound (ha : valid G a) (hb : valid G b)
    {rates q} (block : Reading.Evidence (test G a b) rates s.motion.Weak q)
    (mode : Mode) (dist : Least G a b d) {l} (p : Turns G a b s mode l) :
    hinges G a b + d + 2 - d%2 ≤ l := by
  obtain ⟨k,r⟩ := attach (selector G a b) p
  have need := required_turns (selector G a b) r
  have w : Meter G a b s .weak k := by
    cases mode
    · exact Signed.Detour.Physical.weaker r.counts.2 s.safe
    · exact r.counts.2
  obtain ⟨j,z,le⟩ := Signed.Detour.Physical.lower _ (graph G a b ha hb) block w
  obtain ⟨i,path,lw⟩ := extract G a b z
  have odd : k % 2 = 1 := by simpa [folded,flat] using Signed.Detour.Physical.parity _ w
  have := dist.2 i path
  unfold hinges
  omega

theorem linear (ha : valid G a) (hb : valid G b)
    {rates q} (block : Reading.Evidence (test G a b) rates s.motion.Weak q)
    (fw : Route.Forward (test G a b) s.motion.Strict) (mode : Mode)
    (sp : Sparse G D) (dist : Least G a b d) :
    (∀ l, Turns G a b s mode l → hinges G a b + d + 2 - d%2 ≤ l) ∧
    (∃ l, Schedule G a b s mode l (d+3-d%2) ∧ l < 2*hinges G a b + (14+4*D)*d) ∧
      ∀ k, Meter G a b s mode k → d+3-d%2 ≤ k :=
  ⟨fun _ => lower_bound G a b ha hb block mode dist,
    upper_bound G a b ha hb fw mode sp dist.1,
    (minimum G a b ha hb block fw mode dist).2⟩

theorem shortest (ha : valid G a) (hb : valid G b)
    {rates q} (block : Reading.Evidence (test G a b) rates s.motion.Weak q)
    (fw : Route.Forward (test G a b) s.motion.Strict) (mode : Mode)
    (sp : Sparse G 2) (dist : Least G a b d) :
    ∃ l, Turns G a b s mode l ∧ (∀ k, Turns G a b s mode k → l ≤ k) ∧
      hinges G a b + d + 2 - d%2 ≤ l ∧ l < 2*hinges G a b + 22*d := by
  classical
  obtain ⟨lo,⟨u,p,h⟩,_⟩ := linear G a b ha hb block fw mode sp dist
  have ex : ∃ k, Turns G a b s mode k := ⟨u,p.counts.1⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ w => Nat.find_min' ex w,
    lo _ (Nat.find_spec ex),lt_of_le_of_lt (Nat.find_min' ex p.counts.1) h⟩

end Bloom.Compact.Linear
