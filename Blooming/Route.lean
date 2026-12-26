import Blooming.Seams
import Blooming.Reduction
import Bloom.PatternSwitch

namespace Bloom.Route
open Logic Pattern
open Trace (Flag Settings)
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
abbrev Sites (t : Test m A) := Pose (N t+16)
abbrev Check (t : Test m A) := Sites t → Fin (N t+16) → Prop
def pre : List Flag := [.Z,.guard,.Q]
def arrive : List Flag := [.b,.d,.E,.B,.C]
def depart : List Flag := [.R,.V]
def post : List Flag := [.P,.T,.D,.A,.G,.a]

def advance (s : Settings) : List Flag → Settings
  | [] => s
  | i::l => advance (Trace.toggle s i) l
def first : Settings := fun _ => false
def read := advance first pre
def work := advance read arrive
def release := advance work depart
def doneS : Settings := fun _ => true
theorem done_all : advance release post = doneS := by funext i; cases i <;> rfl

def set (f : Settings) (x : State m A) : Sites t := write t ⟨f,x⟩
def foldedBits := (view t (folded _)).bits
def flatBits := (view t (flat _)).bits
theorem init : set t first (foldedBits t) = folded _ := write_view t (folded _)
theorem finish : set t doneS (flatBits t) = flat _ := write_view t (flat _)

def Turns (L : Check t) (x : State m A) (f : Settings) : List Flag → Prop
  | [] => True
  | i::l => L (set t f x) (flag t i) ∧ Turns L x (Trace.toggle f i) l

theorem perform {x : State m A} {f : Settings} {l : List Flag} {L : Check t}
    (h : Turns t L x f l) : Walk (Motion.Arc L) (set t f x) (set t (advance f l) x) := by
  induction l generalizing f with
  | nil => exact .stay _
  | cons i l ih =>
    refine .step (y:=set t (Trace.toggle f i) x) ⟨flag t i,?_,h.1⟩ (ih h.2)
    conv => rhs; rw [← write_view t (toggle _ _)]
    rw [step_flag];simp only [set,view_write]

def Free (L : Check t) (f : Settings) :=
  ∀ x : Sites t, (view t x).flag = f → ∀ i : Slot m A, x (coord t i) = false → L x (coord t i)

theorem select {L : Check t} {f : Settings} (h : Free t L f)
    (x y : Sites t) (s : (view t x).flag = f) (e : (view t y).flag = f)
    (mono : ∀ i, x i = true → y i = true) :
    Walk (Motion.Arc L) x y := by
  suffices ∀ l : List (Fin (N t+16)), (∀ i, i ∉ l → x i = y i) →
      Walk (Motion.Arc L) x y from this (List.finRange _) (by simp)
  intro l
  induction l generalizing x with
  | nil =>
    intro k
    have eq : x = y := funext (fun i => k i (by simp))
    rw [eq];exact .stay _
  | cons j l ih =>
    intro k
    by_cases eq : x j = y j
    · exact ih x s mono (fun i hi => by
        by_cases m : i = j
        · exact m.symm ▸ eq
        · exact k i (by simp [hi,m]))
    have lo : x j = false := by cases m : x j <;> simp_all
    have hi : y j = true := by cases m : y j <;> simp_all
    rcases cover t j with ⟨name,rfl⟩|⟨a,rfl⟩
    · exact False.elim (eq (congrFun (s.trans e.symm) name))
    · refine .step (y:=toggle x (coord t a)) ⟨coord t a,rfl,h x s a lo⟩
        (ih _ ((step_slot t x a).1.trans s) ?_ ?_)
      · intro i h'
        by_cases b : i = coord t a
        · exact b.symm ▸ hi
        · exact mono i (by simpa [toggle,b] using h')
      · intro i h'
        by_cases b : i = coord t a
        · subst i;simp [toggle,lo,hi]
        · simpa [toggle,b] using k i (by simp [b,h'])

structure Checks (L : Check t) (x y : State m A) : Prop where
  start : Turns t L (foldedBits t) first pre
  load : Free t L read
  approach : Turns t L x read arrive
  exit : Turns t L y work depart
  unload : Free t L release
  endgame : Turns t L (flatBits t) release post

theorem load_entry {L : Check t} (x : State m A)
    (start : Turns t L (foldedBits t) first pre) (load : Free t L read)
    (approach : Turns t L x read arrive) :
    Walk (Motion.Arc L) (folded _) (set t work x) := by
  rw [← init t]
  apply (perform t start).concat
  apply Walk.concat _ (perform t approach)
  apply select t load
  · simp only [set,view_write];rfl
  · simp only [set,view_write]
  intro i hi
  rcases cover t i with ⟨f,rfl⟩|⟨a,rfl⟩
  · simp only [set,write_flag] at hi ⊢;exact hi
  · simp [set,foldedBits,folded] at hi

theorem unload_exit {L : Check t} (y : State m A)
    (exit : Turns t L y work depart) (unload : Free t L release)
    (endgame : Turns t L (flatBits t) release post) :
    Walk (Motion.Arc L) (set t work y) (flat _) := by
  rw [← finish t,← done_all]
  apply (perform t exit).concat
  apply Walk.concat _ (perform t endgame)
  apply select t unload
  · simp only [set,view_write];rfl
  · simp only [set,view_write]
  intro i hi
  rcases cover t i with ⟨f,rfl⟩|⟨a,rfl⟩
  · simp only [set,write_flag] at hi ⊢;exact hi
  · simp [set,flatBits,flat]

structure Forward (L : Check t) : Prop where
  start : Turns t L (foldedBits t) first pre
  load : Free t L read
  approach : ∀ x, Entry t x → Turns t L x read arrive
  exit : ∀ y, Exit t y → Turns t L y work depart
  unload : Free t L release
  endgame : Turns t L (flatBits t) release post
  data : ∀ x i, Ordinary t x → Ordinary t (view t (toggle (set t work x) (coord t i))).bits →
    L (set t work x) (coord t i)

def deployment {T M V : Type} {d : Motion (N t+16) T M V}
    (f : Forward t d.Strict) : Deployment t d where
  atWork := set t work
  enter x e := load_entry t x f.start f.load (f.approach x e)
  leave y e := unload_exit t y (f.exit y e) f.unload f.endgame
  move x y e := by
    obtain ⟨i,h,_⟩ := implement t work e.2.2
    refine ⟨_,h,f.data _ _ e.1 ?_⟩
    rw [set,← h,view_write]
    exact e.2.1

open Spatial
variable {n : Nat}

def backwards (d : Solid n) (s : Pose n) (i : Fin n) :=
  ∀ p q, d.motion.Touch (time.rest (flat n)) p q →
    d.motion.Touch (time.rest (toggle s i)) p q → d.motion.Touch (time.rest s) p q

theorem net_backwards {d : Solid n} (route : Motion.Success (backwards d)) : d.Net := by
  apply Solid.net_test.mpr
  intro p q final i
  have w {a b : Pose n} (path : Walk (Motion.Arc (backwards d)) a b)
      (touch : d.motion.Touch (time.rest b) p q) :
      d.motion.Touch (time.rest a) p q ∧ (a i ≠ b i → d.Paired p q i) := by
    induction path with
    | stay => exact ⟨touch,fun e => False.elim (e rfl)⟩
    | @step x y z edge _ ih =>
      obtain ⟨j,rfl,legal⟩ := edge
      obtain ⟨u,v⟩ := ih touch
      have k := legal _ _ final u
      refine ⟨k,fun ne => ?_⟩
      by_cases eq : i = j
      · subst i;exact ⟨x,k,u⟩
      · exact v (by simpa [toggle,eq] using ne)
  exact (w route final).2 (by simp [folded,flat])

theorem net {d : Solid (N t+16)} (x : State m A) (test : Checks t (backwards d) x x) :
    d.Net := net_backwards ((load_entry t x test.start test.load test.approach).concat
      (unload_exit t x test.exit test.unload test.endgame))

end Bloom.Route
