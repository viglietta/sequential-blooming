import Blooming.OnceLogic

namespace Bloom.Once
open Logic Pattern Route
variable {n m : Nat} {A T M V : Type} [DecidableEq A] {t : Test m A}
variable {d : Motion (N t+16) T M V}

private def fresh (f : Trace.Settings) : List Trace.Flag → Prop
  | [] => True
  | h::hs => f h = false ∧ fresh (Trace.toggle f h) hs

omit [DecidableEq A] in
private theorem onceTurns {s : Trace.Settings} {l : List Trace.Flag} {L : Check t}
    {a : State m A} (p : Turns t L a s l) (ok : fresh s l) : Turns t (only L) a s l := by
  induction l generalizing s with
  | nil => trivial
  | cons i l ih =>
    exact ⟨⟨(write_flag _ _ _).trans ok.1, p.1⟩, ih p.2 ok.2⟩

private theorem onceFree {L : Check t} {f : Trace.Settings} (p : Free t L f) :
    Free t (only L) f := fun x h i e => ⟨e,p x h i e⟩

def Hit (t : Test m A) := ∃ x, Entry t x ∧ x.Y (t.second,true) = true

theorem realize {L : Check t} (fw : Forward t L) (h : Bounds t) (p : Hit t) :
    Motion.Success (only L) := by
  obtain ⟨x,a,w⟩ := p
  obtain ⟨z,i,j,s,_⟩ := (entry_iff h x).mp a
  let y : State m A := { x with z := true }
  have b : Exit t y := (exit_iff h _).mpr ⟨rfl,i,j,s,w⟩
  have en := load_entry t x (onceTurns fw.start (by repeat' constructor))
    (onceFree fw.load) (onceTurns (fw.approach x a) (by repeat' constructor))
  have out := unload_exit t y (onceTurns (fw.exit y b) (by repeat' constructor))
    (onceFree fw.unload) (onceTurns fw.endgame (by repeat' constructor))
  have eq : toggle (Route.set t work x) (coord t .z) = Route.set t work y := by
    funext i
    rcases cover t i with ⟨f,rfl⟩|⟨v,rfl⟩
    · simp [Route.set,toggle]
    · cases v <;> simp [Route.set,toggle,physical,value,y,z]
  refine en.concat (.step ⟨coord t .z,eq.symm,?_,?_⟩ out)
  · simp [Route.set,physical,value,z]
  · apply fw.data _ _ (entry_ordinary a)
    rw [eq,Route.set,view_write]
    exact exit_ordinary b

private def charge (j : Fin m) (x y : State m A) :=
  if y.Y (j,true) = true ∧ x.Y (j,true) = false then 1 else 0

omit [DecidableEq A] in
private theorem backward {j : Fin m} {x y : State m A} {k : Nat}
    (path : Count (Edit t) (charge j) x y k) (cost : k ≤ 0) (out : y.Y (j,true) = true) :
    x.Y (j,true) = true := by
  induction path with
  | stay => exact out
  | @step x y z n e p ih =>
    have w := ih (by omega) out
    cases h : x.Y (j,true)
    · simp [charge,h,w] at cost
    · rfl

private theorem zero_path {x y : Sites t}
    (path : Walk (Motion.Arc (only d.Weak)) x y) :
    Count (Motion.Arc d.Weak) (Trace.meter (view t) (charge t.second)) x y 0 := by
  induction path with
  | stay => exact .stay _
  | @step x y z e p ih =>
    obtain ⟨i,rfl,off,legal⟩ := e
    have val : Trace.meter (view t) (charge t.second) x (toggle x i) = 0 := by
      let a := coord t (.Y (t.second,true))
      change (if (!(toggle x i a)) = true ∧ (!(x a)) = false then 1 else 0) = 0
      by_cases h : a = i
      · simp [h,off]
      · simp [toggle,h]
    have s := Count.step (x:=x) (y:=toggle x i) ⟨i,rfl,legal⟩ ih
    rwa [val] at s

theorem detect (block : Barriers t d) (reads : block.view = view t) (h : Bounds t)
    (p : Motion.Success (only d.Weak)) : Hit t := by
  have c := zero_path (t:=t) (d:=d) p
  rw [← reads] at c
  obtain ⟨x,y,k,en,path,out,le⟩ := Trace.extract_count block.localTests
    entry_ordinary (disjoint h) block.initial block.final c
  exact ⟨x,en,backward (t:=t) path le ((exit_iff h y).mp out).2.2.2.2⟩

theorem relax {d : Motion n T M V} {s z : Pose n}
    (safe : d.Clear (d.clock.rest s)) (p : Walk (Motion.Arc (only d.Strict)) s z) :
    Walk (Motion.Arc (only d.Weak)) s z := by
  induction p with
  | stay => exact .stay _
  | step e _ ih =>
    obtain ⟨i,rfl,off,strict⟩ := e
    have weak := d.step_clear strict safe
    have last := weak d.clock.finish
    rw [Clock.endpoint] at last
    exact .step ⟨i,rfl,off,weak⟩ (ih last)

theorem iff_hit (fw : Forward t d.Strict) (block : Barriers t d)
    (reads : block.view = view t) (h : Bounds t)
    (safe : d.Clear (d.clock.rest (folded _))) :
    (Motion.Success (only d.Strict) ↔ Hit t) ∧ (Motion.Success (only d.Weak) ↔ Hit t) :=
  ⟨⟨fun p => detect block reads h (relax safe p), realize fw h⟩,
    ⟨detect block reads h, fun p => relax safe (realize fw h p)⟩⟩

end Bloom.Once
