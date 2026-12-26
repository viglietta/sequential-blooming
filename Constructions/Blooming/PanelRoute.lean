import Blooming.PanelFar
import Blooming.AngleFraction

namespace Bloom.Route
open Spatial Pattern Logic Spatial.Panel Spatial.Panel.Strip
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
  {d : Solid (N t+16)} {a : Strip d}

def Sky (f : Trace.Settings) (d : Solid (N t+16)) :=
  ∀ s : Fin (N t+16) → Time, (∀ i, s (flag t i) = if f i then time.finish else time.start) →
    Far d s

theorem free_of_sky {f : Trace.Settings} (b : a.Clearance)
    (op : f .Q = true) (go : f .guard = true) (h : Sky t f d) :
    Free t d.motion.Strict f := by
  intro x e i _
  have same (j : Trace.Flag) : x (flag t j) = f j := congrFun e j
  apply b.both (slotNum t i) ((same _).trans op) ((same _).trans go)
  intro v
  apply h
  intro j
  change Solid.put (time.rest x) (coord t i) v (flag t j) = _
  simp [Solid.put,Clock.rest,same]

def Shift (d : Solid (N t+16)) :=
  ∀ x i, Ordinary t x → Ordinary t (view t (toggle (set t work x) (coord t i))).bits →
    ∀ v, Far d (Solid.put (time.rest (set t work x)) (coord t i) v)

theorem from_sky (b : a.Clearance)
    (start : Turns t d.motion.Strict (foldedBits t) first pre)
    (loading : Sky t read d)
    (approach : ∀ x, Entry t x → Turns t d.motion.Strict x read arrive)
    (exit : ∀ y, Exit t y → Turns t d.motion.Strict y work depart)
    (unloading : Sky t Route.release d)
    (endgame : Turns t d.motion.Strict (flatBits t) Route.release post)
    (data : Shift t d) : Forward t d.motion.Strict := by
  refine ⟨start,free_of_sky t b rfl rfl loading,approach,exit,
    free_of_sky t b rfl rfl unloading,endgame,?_⟩
  intro x i e g
  have op (j : Trace.Flag) : set t work x (flag t j) = work j := write_flag ..
  exact b.both (x:=set t work x) (slotNum t i) (op .Q) (op .guard) (data x i e g)

end
end Bloom.Route
