import Blooming.LinearTrace
import Blooming.Route
import Blooming.Target

namespace Bloom.Compact.Linear.Physical
open Logic Pattern Route
open Bloom.Trace (Flag Settings)
open Target (fee)
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

def distance {n : Nat} (x y : Pose n) := diff (List.finRange n) x y
def before (v : State m A) := distance (Route.set t Route.read (foldedBits t)) (Route.set t Route.read v)
def after (v : State m A) := distance (Route.set t release v) (Route.set t release (flatBits t))

abbrev Quiet (L : Check t) (x y : Sites t) (r : Nat) :=
  Trace (Motion.Arc L) (fee (coord t .z)) x y r 0
variable {x y z : Sites t} {L : Check t} {a b : Nat}

theorem advanceQuiet (e : Motion.Arc L x y) (same : x (coord t .z) = y (coord t .z))
    (g : Quiet t L y z b) : Quiet t L x z (b+1) := by
  have h : Quiet t L x y 1 := by simpa [fee,same] using (Trace.single (fee:=fee (coord t .z)) e)
  rw [Nat.add_comm]
  exact h.trans g

theorem flags {v : State m A} {f : Settings} {l : List Flag}
    (h : Turns t L v f l) : Quiet t L (Route.set t f v) (Route.set t (advance f l) v) l.length := by
  induction l generalizing f with
  | nil => exact .stay _
  | cons i l ih =>
    have e : Route.set t (Trace.toggle f i) v = toggle (Route.set t f v) (flag t i) := by
      conv => rhs; rw [← write_view t (toggle _ _)]
      rw [step_flag];simp only [Route.set,view_write]
    exact advanceQuiet t ⟨flag t i,e,h.1⟩ (by rw [e];simp [toggle]) (ih h.2)

theorem choose {L : Check t} {f : Settings} (h : Free t L f)
    (x y : Sites t) (s : (view t x).flag = f) (e : (view t y).flag = f)
    (sel : x (coord t .z) = y (coord t .z))
    (mono : ∀ i, x i = true → y i = true) :
    Quiet t L x y (distance x y) := by
  suffices ∀ l : List (Fin (N t+16)), l.Nodup → (∀ i, i ∉ l → x i = y i) →
      Quiet t L x y (diff l x y) from this (List.finRange _) (List.nodup_finRange _) (by simp)
  intro l
  induction l generalizing x with
  | nil =>
    intro nd k
    have eq : x = y := funext (fun i => k i (by simp))
    rw [eq];exact .stay _
  | cons j l ih =>
    intro nd k
    by_cases eq : x j = y j
    · rw [diff_cons,ite_eq_left eq,Nat.zero_add]
      exact ih x s sel mono (List.nodup_cons.mp nd).2 (fun i hi => by
        by_cases m : i = j
        · exact m.symm ▸ eq
        · exact k i (by simp [hi,m]))
    have lo : x j = false := by cases m : x j <;> simp_all
    have hi : y j = true := by cases m : y j <;> simp_all
    rcases cover t j with ⟨name,rfl⟩|⟨a,rfl⟩
    · exact False.elim (eq (congrFun (s.trans e.symm) name))
    · have ne : coord t .z ≠ coord t a := by intro g; exact eq (g ▸ sel)
      have stay : (toggle x (coord t a)) (coord t .z) = x (coord t .z) := by simp [toggle,ne]
      obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
      have eqd : diff l x y = diff l (toggle x (coord t a)) y := local_eq l (fun i hi => by
        have n : i ≠ coord t a := fun e => miss (e ▸ hi)
        simp [toggle,n])
      rw [diff_cons,ite_eq_right eq,eqd,Nat.add_comm]
      refine advanceQuiet t ⟨coord t a,rfl,h x s a lo⟩ stay.symm
        (ih _ ((step_slot t x a).1.trans s) (stay.trans sel) ?_ nd ?_)
      · intro i h'
        by_cases b : i = coord t a
        · exact b.symm ▸ hi
        · exact mono i (by simpa [toggle,b] using h')
      · intro i h'
        by_cases b : i = coord t a
        · subst i;simp [toggle,lo,hi]
        · simpa [toggle,b] using k i (by simp [b,h'])

theorem load {L : Check t} (f : Forward t L) {v : State m A} (h : Entry t v)
    (hz : v.z = false) : Quiet t L (folded _) (Route.set t work v) (pre.length + before t v + arrive.length) := by
  have u : Quiet t L (Route.set t Route.read (foldedBits t)) (Route.set t Route.read v) (before t v) := by
    apply choose t f.load
    · simp only [Route.set,view_write]
    · simp only [Route.set,view_write]
    · simp [Route.set,foldedBits,folded]; exact hz
    intro i hi
    rcases cover t i with ⟨j,rfl⟩|⟨a,rfl⟩
    · simp only [Route.set,write_flag] at hi ⊢;exact hi
    · simp [Route.set,foldedBits,folded] at hi
  rw [← init t]
  exact (((flags t f.start).trans u).trans (flags t (f.approach v h)))

theorem unload {L : Check t} (f : Forward t L) {v : State m A} (h : Exit t v)
    (hz : v.z = true) : Quiet t L (Route.set t work v) (flat _) (depart.length + after t v + post.length) := by
  have u : Quiet t L (Route.set t release v) (Route.set t release (flatBits t)) (after t v) := by
    apply choose t f.unload
    · simp only [Route.set,view_write]
    · simp only [Route.set,view_write]
    · simp [Route.set,flatBits,flat]; exact hz
    intro i hi
    rcases cover t i with ⟨j,rfl⟩|⟨a,rfl⟩
    · simp only [Route.set,write_flag] at hi ⊢;exact hi
    · simp [Route.set,flatBits,flat]
  rw [← finish t,← done_all]
  exact (((flags t (f.exit v h)).trans u).trans (flags t f.endgame))

end Bloom.Compact.Linear.Physical
