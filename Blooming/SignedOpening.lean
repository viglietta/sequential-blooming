import Blooming.SignedSource
import Blooming.PartialMinimum
import Blooming.Spare
namespace Bloom.Signed
open MachineGraph Spatial Target Logic
open SingleCut (Instance)
variable {n : Nat} (I : Instance n)

theorem spare : Spare.Ready (register I) (stop n) := by
  apply Spare.ready _ _ _ (graph I)
  intro e
  have h := congrFun e (tagS n)
  simp [start,stop,tagS,tagT] at h

theorem no_shortcut {x y : Node n} {k : ℕ} (u : x = start n) (v : y = stop n)
    (c : Count (adjacent I) (fun _ _ => 1) x y k) : 2 ≤ k := by
  have ne : start n ≠ stop n := by
    intro e
    have h := congrFun e (tagS n)
    simp [start,stop,tagS,tagT] at h
  have dis : ¬ adjacent I (start n) (stop n) := by
    have a : ¬ plain (start n) := by simp [plain,start]
    have b : ¬ plain (stop n) := by simp [plain,stop]
    simp [adjacent,link,ne,a,b]
  have a : x ≠ y := by rw [u,v]; exact ne
  have nd : ¬ adjacent I x y := by rw [u,v]; exact dis
  clear u v
  cases c with
  | stay => exact (a rfl).elim
  | step e tail =>
    cases tail with
    | stay => exact False.elim (nd e)
    | step => omega

theorem count_full {m k : Nat} {d : Solid m} {x y : Pose m}
    (i : Fin m) (p : d.Straight x y k) (safe : d.motion.Clear (time.rest x)) :
    ∃ a, Count (Motion.Arc d.motion.Weak) (fee i) x y a ∧ a + (x i).toNat = (y i).toNat := by
  induction p with
  | done => exact ⟨0,.stay _,by simp⟩
  | @move s t j k opens h _ ih =>
    have weak := d.motion.step_clear h safe
    have last := weak d.motion.clock.finish
    rw [Clock.endpoint] at last
    obtain ⟨a,path,b⟩ := ih last
    refine ⟨_,.step ⟨j,rfl,weak⟩ path,?_⟩
    by_cases e : i = j
    · subst i
      simp [fee,toggle,opens] at b ⊢
      omega
    · simp [fee,toggle,e] at b ⊢
      exact b

abbrev hinges := N (register I) + 16

theorem no_straight (d : Solid (hinges I))
    (block : Barriers (register I) d.motion)
    (coord : Fin (hinges I)) (sel : ∀ s, (block.view s).bits.z = s coord) :
    ¬d.Straight (folded _) (flat _) (hinges I) := by
  intro p
  obtain ⟨a,path,b⟩ := count_full coord p d.safe
  have eq : fee coord = Trace.meter block.view Logic.toll := by
    funext x y
    simp [fee,Trace.meter,toll,sel]
  rw [eq] at path
  obtain ⟨k,q,le⟩ := block.turns (graph I) path
  have min := no_shortcut I rfl rfl q
  simp [folded,flat] at b
  omega

theorem shortest (d : Solid (hinges I))
    (rates : Reading.Rates) (q : Route.Sites (register I) → ℝ)
    (h : Reading.Evidence (register I) rates d.motion.Weak q)
    {i : Fin (hinges I)} {u : Time} {k : ℕ} (hu : 0 < u.val ∧ u.val < 1)
    (p : d.Paused i u (time.rest (folded _)) (time.rest (flat _)) k) :
    d.Net ∧ k = hinges I + 1 ∧
      ∀ l, d.Segments (time.rest (folded _)) (time.rest (flat _)) l → k ≤ l := by
  have a := no_straight I d (Reading.barriers (graph I).bounds h)
    (Pattern.coord (register I) .z) (Pattern.read_z _)
  obtain ⟨net,e,_,b⟩ := Solid.optimal_pause hu p a
  exact ⟨net,e,b⟩
end Bloom.Signed
