import Blooming.PlanInput
import Blooming.MarkedDistance
import Blooming.CompactOpening
import Blooming.DetourPhysical

namespace Bloom.Compact
open SingleCut.Marked (valid)
open Spatial Search Target
noncomputable section
variable {m : Nat} (G : Net m) (a b : Logic.Word m)

abbrev selector := Pattern.coord (test G a b) .z
def Meter (d : Solid (hinges G a b)) (mode : Mode) (k : Nat) :=
  Count (Motion.Arc (legal d mode)) (fee (selector G a b)) (folded _) (flat _) k

theorem physical (ha : valid G a) (hb : valid G b)
    {d : Solid (hinges G a b)} {rates q}
    (h : Reading.Evidence (test G a b) rates d.motion.Weak q)
    (fw : Route.Forward (test G a b) d.motion.Strict) (mode : Mode) (k : Nat) :
    Meter G a b d mode k ↔
    (∃ l, Count (reversal G) (fun _ _ => 1) a b l ∧ l+2 ≤ k) ∧ k % 2 = 1 := by
  have g := graph G a b ha hb
  constructor
  · intro p
    have w : Meter G a b d .weak k := by
      cases mode
      · exact Signed.Detour.Physical.weaker p d.safe
      · exact p
    obtain ⟨r,z,le⟩ := Signed.Detour.Physical.lower _ g h w
    obtain ⟨l,u,y⟩ := extract G a b z
    have parity := Signed.Detour.Physical.parity _ w
    exact ⟨⟨l,u,le_trans y le⟩,by simpa [folded,flat] using parity⟩
  · intro e
    have p := Signed.Detour.Physical.selector _ g.bounds fw ((spectrum G a b ha hb k).mpr e)
    cases mode
    · exact p
    · exact Signed.Detour.Physical.weaker p d.safe

def Least (d : ℕ) :=
  Count (reversal G) (fun _ _ => 1) a b d ∧
    ∀ l, Count (reversal G) (fun _ _ => 1) a b l → d ≤ l

theorem minimum (ha : valid G a) (hb : valid G b)
    {d : Solid (hinges G a b)} {rates q}
    (h : Reading.Evidence (test G a b) rates d.motion.Weak q)
    (fw : Route.Forward (test G a b) d.motion.Strict)
    (mode : Mode) {l} (dist : Least G a b l) :
    Meter G a b d mode (l+3-l%2) ∧ ∀ k, Meter G a b d mode k → l+3-l%2 ≤ k := by
  refine ⟨(physical G a b ha hb h fw mode _).mpr ⟨⟨l,dist.1,by omega⟩,by omega⟩,?_⟩
  intro k p
  obtain ⟨⟨r,w,lw⟩,odd⟩ := (physical G a b ha hb h fw mode _).mp p
  have := dist.2 r w
  omega

def finalBits :=
  combine G a b (stop b) (stop b) (fun _ => true) (fun j => !(stop b j)) false

theorem final_prepared (ha : valid G a) (hb : valid G b) :
    Spare.Prepared (test G a b) (stop b) (spare m G.length) (finalBits G a b) := by
  apply prepare G a b ha hb
  apply build G a b _ _ _ _ _ _ (valid_stop G a b hb) (valid_stop G a b hb)
  · intro j
    rw [SignedLocal.agreement_exact]
    simp
  · have step (xs : List (Fin (m+2))) : (xs.map (fun _ => true.toNat)).sum = xs.length := by
      induction xs with
      | nil => rfl
      | cons i l ih => simp [Nat.add_comm]
    rw [SignedLocal.high,step,List.length_finRange]
    simp

def fraction := Plan.pause (test G a b) (spare m G.length)

theorem fraction_ok (ha : valid G a) (hb : valid G b) :
    0 < (fraction G a b : ℝ) ∧ (fraction G a b : ℝ) < 1 := by
  have p := final_prepared G a b ha hb
  obtain ⟨h,k,l,r⟩ := p.inputs (graph G a b ha hb).bounds
  have w := Pause.one_pause h k l r
  rw [fraction,Plan.pause_value]
  exact ⟨w.1,w.2.1⟩

def instant (ha : valid G a) (hb : valid G b) : Time :=
  ⟨fraction G a b,(fraction_ok G a b ha hb).1.le,(fraction_ok G a b ha hb).2.le⟩

def instructions := Plan.order (test G a b) (stop b) (spare m G.length) (finalBits G a b)

end
end Bloom.Compact
