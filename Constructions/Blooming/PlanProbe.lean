import Blooming.PlanBranch
import Blooming.PlanMargin
import Blooming.OneGap

namespace Bloom.Plan
open Spatial Logic Pattern Route
open Spatial.Solid (Setting)
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
    (f : Word m) (i : A) (a : A → Bool) (r : Reading.Rates)

def Separation {phase z} (s : Sample t f i a r phase z) (delta : ℝ) :=
  s.L ≤ delta ∨ s.R ≤ delta ∨ -(s.g+s.c*s.q) ≤ delta ∨
  s.q+0.60*(M t:ℝ)*r.ε ≤ delta ∨ -0.20*(M t:ℝ)*r.ε-s.q ≤ delta

variable {t f i a r}
theorem separated {phase z} {s : Sample t f i a r phase z} {delta}
    (h : s.clear) (p : Separation t f i a r s delta) : 0 < delta := by
  obtain ⟨lo,hi,L,R,top⟩ := h
  rcases p with u|u|u|u|u <;> linarith

variable (t f i a r)
def Probe (D : Solid (N t+16)) (s : Setting (N t+16)) (k : Fin (N t+16))
    (v : Time) (phase : Reading.Phase) (z : ℝ) :=
  ∀ F G, k ∈ D.tree.path F → k ∉ D.tree.path G →
    (refined (n:=N t) F ∨ refined (n:=N t) G) →
    ∃ w : V, ∀ p q : D.Point, p.face = F → q.face = G → Moves s k p →
      let delta := dot w (D.motion.place s q) - dot w (loc s k p v)
      0 < delta ∨ ∃ obs : Sample t f i a r phase z, Separation t f i a r obs delta

variable {t f i a r} {D : Solid (N t+16)} {u : Time}
theorem on_branch {s : Setting (N t+16)} {k p z}
    (h : Probe t f i a r D s k u p z) (b : Bounds t) (ne : p ≠ .exit)
    (g : Good t f i a p z) : LocalAt t D s k u := by
  intro x y moving away data
  have src : k ∈ D.tree.path x.face := by
    by_contra gone
    apply moving
    rw [stationary s k gone,stationary s k gone]
  obtain ⟨w,h⟩ := h _ _ src away data
  have l : 0 < dot w (D.motion.place s y) - dot w (loc s k x u) := by
    rcases h x y rfl rfl moving with ok|⟨obs,test⟩
    · exact ok
    exact separated (obs.safe b ne g) test
  exact fun e => (sub_pos.mp l).ne (congrArg (dot w) e)

def probes (t : Test m A) (f : Word m) (i : A) (a : A → Bool) (r : Reading.Rates)
    (d : Solid (N t+16)) (u : Time) (y : Trace.Settings) : List Trace.Flag → Prop
  | [] => True
  | j::js => (∀ v : Time, 0 < v.val → Probe t f i a r d
        (frozen t u (loaded f i a) y) (flag t j) v .entry u.val) ∧
      probes t f i a r d u (Trace.toggle y j) js

theorem run_probes {y js} (h : probes t f i a r D u y js) (b : Bounds t)
    (g : Good t f i a .entry u.val) :
    SweepTests t D u (loaded f i a) y js := by
  induction js generalizing y with
  | nil => trivial
  | cons j js ih => exact ⟨fun v hv => on_branch (h.1 v hv) b (by decide) g,ih h.2⟩

def Measured (t : Test m A) (f : Word m) (i : A) (a : A → Bool) (r : Reading.Rates)
    (d : Solid (N t+16)) (u : Time) :=
  probes t f i a r d u Route.read arrive ∧
  ∀ v : Time, u.val < v.val → Probe t f i a r d
    (time.rest (Route.set t work (loaded f i a))) (coord t .z) v .ordinary v.val

theorem measured {s adj} (g : Graph t adj s f) (h : Measured t f i a r D u)
    (p : Spare.Prepared t f i a) (hu : u.val = (pause t i:ℝ))
    (sh : D.tree = Pattern.tree (N t)) (fw : Forward t D.motion.Strict) :
    Six t f i a D u := by
  have b := g.bounds
  obtain ⟨⟨x,e⟩,_⟩ := Route.witnesses _ g
  constructor
  · have good := (clears b p hu.ge u.property.2).2 hu
    exact inherit_turns _ sh ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (fw.approach x e)
      (run_probes h.1 b good)
  apply (split_time _ _).mpr
  intro v lo _ x y moving away
  refine on_branch (h.2 v lo) b (by decide)
    (clears b p (hu.ge.trans lo.le) v.property.2).1 x y moving away (.inl ?_)
  by_contra bad
  have out : coord t .z ∉ D.tree.path x.face := by
    rw [sh]
    intro mem
    obtain ⟨j,eq⟩ := fixedPath bad _ mem
    exact coord_ne t .z j eq
  apply moving
  rw [stationary _ _ out,stationary _ _ out]

end
end Bloom.Plan
