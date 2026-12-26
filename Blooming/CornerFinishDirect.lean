import Blooming.CornerFinishArc

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}

theorem direct {d : Solid n} {i : Fin n} (u : Setting n)
    {y z : d.Point} (a : y.face = i.succ) (b : z.face = d.tree.parent i)
    (move : Moves u i y) (t : Time) (pos : 0 < t.val) :
    loc u i y t ≠ d.motion.place u z := by
  let l := d.tree.path (d.tree.parent i)
  have e (r : Time) :
      loc u i y r = d.action.place u l ((d.hinge i).act r.val y.p) := by
    change d.action.place _ (d.tree.path y.face) _ = _
    rw [a,d.tree.step,Action.append,outside _ _ (d.tree.prior _)]
    change d.action.place u l (d.action.act i (put u i r i) y.p) = _
    rw [show put u i r i = r by simp [put]]
    rfl
  have off : (d.hinge i).act 0 y.p ≠ (d.hinge i).act 1 y.p := by
    intro h
    apply move
    rw [e,e,show time.start.val = 0 from rfl,show time.finish.val = 1 from rfl,h]
  have high := Solid.leaves_support (i:=i) (x:=y.p) (a ▸ y.mem) off pos
  intro hit
  change loc u i y t = d.action.place u (d.tree.path z.face) z.p at hit
  rw [e,b] at hit
  rw [(d.action.inject u l _ _).mp hit] at high
  exact high.not_ge (z.mem.1 _)

theorem eq_face {f : Fin (n+17)} (u : Flag) (h : u ≠ .Q)
    (e : kind (face (n:=n) f) = some u) :
    f = number (Pattern.label u) := by
  rw [←number_face (n:=n) f]
  generalize face (n:=n) f = l at e ⊢
  rcases l with _|⟨g|i⟩
  · cases e
  · simp only [kind] at e
    split at e
    · exact (h (Option.some.inj e.symm)).elim
    cases Option.some.inj e
    rfl
  · exact (h (Option.some.inj e.symm)).elim

theorem eq_parent {f : Fin (n+17)} (u : Option Flag) (h : u ≠ some .Q)
    (e : kind (face (n:=n) f) = u) :
    f = number (u.map Sum.inl) := by
  cases u with
  | some g => exact eq_face g (fun t => h (congrArg some t)) e
  | none =>
    rw [←number_face (n:=n) f]
    generalize face (n:=n) f = l at e ⊢
    rcases l with _|⟨j|i⟩
    · rfl
    · simp [kind] at e
      split at e <;> cases e
    · cases e

end Finish
end
end Bloom.Plan.MeshCert
