import Blooming.PlanBranch
import Blooming.PanelTravel

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

def panelFace (f : Fin (n+17)) := ∃ k, ∃ h : k ≤ n, f = atF k h
def member (f : Fin (n+17)) := panelFace (n:=n) f ∨ f = (gate n).succ

variable {x y : V}
include a in
theorem common {i j : Nat} {p : i ≤ n} {q : j ≤ n} (l : i ≤ j)
    (hx : d.onFace (atF i p) x) (hy : d.onFace (atF j q) y)
    (e : place d s (atF i p) x = place d s (atF j q) y) :
    ∀ t, place d t (atF i p) x = place d t (atF j q) y := by
  obtain ⟨_,b,h⟩ := a.pack s l q
  exact (Panel.ordinary b hx (h _ hy) e).2

include a in
theorem cap_common {i : Nat} {p : i ≤ n} (opened : s (gate n) = time.finish)
    (hx : d.onFace (atF i p) x) (hy : d.onFace (gate n).succ y)
    (e : place d s (atF i p) x = place d s (gate n).succ y) :
    ∀ t, place d t (atF i p) x = place d t (gate n).succ y := by
  obtain ⟨_,b,_⟩ := a.pack s p le_rfl
  have full : Guard.Opened (a.endLink.outward s) a.k := by
    have sl := a.slope n le_rfl
    have small : a.μ ≤ a.k / 4096 := a.mass
    exact ⟨a.pos,a.tiny,congrArg Subtype.val opened,sl.trans (by linarith [a.pos]),a.endA,a.endB⟩
  have h : atF n (le_refl n) = d.tree.parent (gate n) := by
    rw [a.tree,gate,tree_parent]; rfl
  rw [h] at b
  exact (Panel.guard a.endLink b full a.mass hx hy e).2

include a in
theorem invariant (opened : s (gate n) = time.finish)
    {f g} (fx : member (n:=n) f) (gy : member (n:=n) g)
    (hx : d.onFace f x) (hy : d.onFace g y)
    (e : place d s f x = place d s g y) : ∀ t, place d t f x = place d t g y := by
  rcases fx with ⟨i,h,rfl⟩|rfl <;> rcases gy with ⟨j,k,rfl⟩|rfl
  · rcases le_total i j with h|h
    · exact a.common s h hx hy e
    exact fun t => (a.common s h hy hx e.symm t).symm
  · exact a.cap_common s opened hx hy e
  · exact fun t => (a.cap_common s opened hy hx e.symm t).symm
  · have same := place_inj _ _ _ e
    subst y
    exact fun _ => rfl

include a in
theorem material (opened : s (gate n) = time.finish)
    {p q : d.Point} (hp : member p.face) (hq : member q.face) (hit : d.motion.Touch s p q) :
    d.Glued p q :=
  Panel.glued (a.invariant s opened hp hq p.mem q.mem hit)

include a in
theorem safe {k : Fin (n+16)} (ne : k ≠ gate n) (opened : s (gate n) = time.finish)
    {p q : d.Point} (hp : member p.face) (hq : member q.face) (mov : Plan.Moves s k p)
    (away : k ∉ d.tree.path q.face) (t : Time) : Plan.loc s k p t ≠ d.motion.place s q := by
  intro hit
  rw [← Plan.stationary s k away t] at hit
  have mat := a.material (Solid.put s k t) (by simp [Solid.put,ne.symm,opened]) hp hq hit
  apply mov
  apply (d.place_glued (Solid.put s k time.start) p q mat).trans
  exact ((Plan.stationary s k away _).trans (Plan.stationary s k away _).symm).trans
    (d.place_glued (Solid.put s k time.finish) p q mat).symm

end Strip
end
end Bloom.Spatial.Panel
