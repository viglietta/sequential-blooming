import Blooming.PanelGap

namespace Bloom.Spatial.Panel
open Fan
noncomputable section
variable {n : Nat} {d : Solid n} {c : Chart} {i : Fin n}
  {f g : Fin (n+1)} {u v : Sheet} {s : Fin n → Time} {μ : ℝ}

def place (d : Solid n) (s : Fin n → Time) (f : Fin (n+1)) (x : V) :=
  d.action.place s (d.tree.path f) x

theorem place_step (s : Fin n → Time) (x : V) :
    place d s i.succ x =
      place d s (d.tree.parent i) ((d.hinge i).act (s i).val x) := by
  rw [place,d.tree.step,Action.append]
  rfl

theorem place_inj (d : Solid n) (s : Fin n → Time) (f : Fin (n+1)) :
    Function.Injective (place d s f) := by
  intro x y h
  exact (d.action.inject s (d.tree.path f) x y).mp h

structure Link (c : Chart) (d : Solid n) (i : Fin n) (u v : Sheet) : Prop where
  first : Graph c d (d.tree.parent i) u
  last : Graph c d i.succ v

namespace Link
variable (l : Link c d i u v)
def bend (s : Fin n → Time) : Bend :=
  ⟨u,v,c.read (d.pin i),l.first.tight.mp (d.parent _),l.last.tight.mp (d.child _),
    (s i).val,(s i).property.1,(s i).property.2⟩
def outward (s : Fin n → Time) : Bend :=
  ⟨v,u,c.read (d.pin i),l.last.tight.mp (d.child _),l.first.tight.mp (d.parent _),
    (s i).val,(s i).property.1,(s i).property.2⟩

theorem direct (s : Fin n → Time) (x : V) :
    c.read ((d.hinge i).act (s i).val x) = (l.outward s).apply (c.read x) := by
  rw [Solid.hinge,Hinge.act]
  simp only [Chart.plus,Chart.turn_map,Chart.vector_map,l.last.normal,l.first.normal,Chart.minus]
  rfl

def undo (d : Solid n) (i : Fin n) (s : Fin n → Time) (x : V) :=
  d.pin i + turn (vector (d.plane (d.tree.parent i)) (d.plane i.succ)) (s i).val (x-d.pin i)

theorem undo_place (x : V) :
    place d s i.succ (undo d i s x) = place d s (d.tree.parent i) x := by
  rw [place_step,undo,Solid.hinge,Hinge.act]
  simp only [add_sub_cancel_left,Chart.reverse_turn,add_sub_cancel]

theorem undo_read (s : Fin n → Time) (x : V) :
    c.read (undo d i s x) = (l.bend s).apply (c.read x) := by
  rw [undo,c.plus,c.turn_map,c.vector_map,l.first.normal,l.last.normal,c.minus]
  rfl
end Link

inductive Chain (c : Chart) (d : Solid n) (s : Fin n → Time)
    (f : Fin (n+1)) (u : Sheet) : Fin (n+1) → Sheet → List Bend → Prop
  | start : Chain c d s f u f u []
  | step {i : Fin n} {v z : Sheet} {bs} (l : Link c d i v z)
      (t : Chain c d s f u (d.tree.parent i) v bs) :
      Chain c d s f u i.succ z (l.bend s :: bs)

variable {bs : List Bend} {x y : V}
namespace Chain
variable (t : Chain c d s f u g v bs)
include t

theorem travel (x : V) :
    ∃ z, place d s g z = place d s f x ∧ c.read z = run (c.read x) bs := by
  induction t with
  | start => exact ⟨x,rfl,rfl⟩
  | @step i _ _ _ l _ ih =>
    obtain ⟨y,p,q⟩ := ih
    exact ⟨_,(Link.undo_place (i:=i) y).trans p,by rw [l.undo_read,q];rfl⟩

theorem hit (e : place d s f x = place d s g y) : run (c.read x) bs = c.read y := by
  obtain ⟨z,p,q⟩ := t.travel x
  exact q.symm.trans (congrArg c.read (place_inj d s g (p.trans e)))

theorem diff (p : V) : Guard.diff p bs = v.atP p - u.atP p := by
  induction t with
  | start => simp [Guard.diff]
  | step l _ ih =>
    rw [Guard.diff,ih]
    simp only [Bend.delta,Link.bend]
    ring

theorem patch (a : u.residual (c.read x) = 0) (small : ∀ b ∈ bs, b.Small μ) :
    Patch (c.read x) μ bs v := by
  induction t with
  | start => exact .start _ a
  | step l _ ih =>
    obtain ⟨h,p⟩ := List.forall_mem_cons.mp small
    exact .extend (l.bend s) h (ih p)

theorem fixed (a : u.residual (c.read x) = 0) (eq : ∀ b ∈ bs, b.delta (c.read x) = 0) :
    v.residual (c.read x) = 0 ∧ ∀ z, place d z f x = place d z g x := by
  induction t with
  | start => exact ⟨a,fun _ => rfl⟩
  | @step i _ r _ l _ ih =>
    obtain ⟨h,p⟩ := List.forall_mem_cons.mp eq
    obtain ⟨b,e⟩ := ih p
    have j : r.residual (c.read x) = 0 := by
      simp only [Sheet.residual,Bend.delta,Link.bend] at h b ⊢
      linarith
    refine ⟨j,fun z => ?_⟩
    rw [place_step,d.fixes _ _ (l.last.tight.mpr j) (l.first.tight.mpr b),e]

end Chain

end
end Bloom.Spatial.Panel
