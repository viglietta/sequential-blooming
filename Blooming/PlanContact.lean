import Blooming.Plan

namespace Bloom.Plan
open Spatial
open Spatial.Solid (Setting put)
noncomputable section
variable {n : Nat} {d : Solid n} (s : Setting n) (i : Fin n)
  {p q : d.Point} {l r : Time}

def loc (s : Setting n) (i : Fin n) (p : d.Point) (x : Time) :=
  d.motion.place (put s i x) p

def Moves (s : Setting n) (i : Fin n) (p : d.Point) :=
  loc s i p time.start ≠ loc s i p time.finish

theorem outside {v} (away : i ∉ v) (a : V) (x : Time) :
    d.action.place (put s i x) v a = d.action.place s v a := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    simp only [List.mem_cons,not_or] at away
    change d.action.act j (put s i x j) (d.action.place _ v a) =
      d.action.act j (s j) (d.action.place s v a)
    rw [ih away.2,show put s i x j = s j by simp [put,Ne.symm away.1]]

theorem stationary (h : i ∉ d.tree.path p.face) (x : Time) :
    loc s i p x = d.motion.place s p := outside s i h p.p x

theorem inside (h : i ∈ d.tree.path p.face) :
    ∃ a, ∀ x, loc s i p x =
      d.action.place s (d.tree.path (d.tree.parent i)) (d.action.act i x a) := by
  obtain ⟨v,next,eq⟩ := d.tree.split h
  refine ⟨d.action.place s v p.p,fun x => ?_⟩
  change d.action.place _ (d.tree.path p.face) p.p = _
  rw [eq,Action.append,outside s i (d.tree.prior i)]
  change d.action.place _ _ (d.action.act i (put s i x i) (d.action.place _ v p.p)) = _
  rw [outside s i next,show put s i x i = x by simp [put]]

theorem determined {a b : Time} (ne : a ≠ b)
    (h : loc s i p a = loc s i p b) (x y : Time) :
    loc s i p x = loc s i p y := by
  by_cases mem : i ∈ d.tree.path p.face
  · obtain ⟨v,f⟩ := inside s i mem
    rw [f,f,d.action.inject] at h
    have k := d.action.rigid i v _ _ ne h
    rw [f,f,k,k]
  rw [stationary s i mem,stationary s i mem]

def CheckAt (d : Solid n) (s : Setting n) (i : Fin n) (x : Time) :=
  ∀ p q : d.Point, Moves s i p → i ∉ d.tree.path q.face →
    loc s i p x ≠ d.motion.place s q

theorem split_time : increase d s i l r ↔
    ∀ y : Time, l.val < y.val → y.val ≤ r.val → CheckAt d s i y := by
  constructor
  · intro inc y lo hi a b moves away contact
    rw [← stationary s i away y] at contact
    have c : loc s i a l = loc s i b l := inc l y le_rfl lo.le hi a b contact
    rw [stationary s i away] at c contact
    exact moves (determined s i (fun e => lo.ne (congrArg Subtype.val e))
      (c.trans contact.symm) _ _)

  intro safe x y lx xy yr a b hit
  change loc s i a x = loc s i b x
  change loc s i a y = loc s i b y at hit
  rcases xy.eq_or_lt with e|lt
  · rwa [Subtype.ext e]
  have side {p q : d.Point} (away : i ∉ d.tree.path q.face)
      (h : loc s i p y = loc s i q y) : loc s i p x = loc s i q x := by
    rw [stationary s i away] at h ⊢
    have off : ¬ Moves s i p := fun u => safe _ (lx.trans_lt lt) yr p q u away h
    have const := determined s i (show time.start ≠ time.finish from
      fun e => zero_ne_one (congrArg Subtype.val e)) (not_ne_iff.mp off)
    exact (const x y).trans h
  by_cases m : i ∈ d.tree.path a.face
  · by_cases k : i ∈ d.tree.path b.face
    · obtain ⟨p,f⟩ := inside s i m
      obtain ⟨q,g⟩ := inside s i k
      rw [f,g,d.action.inject] at hit
      rw [f,g,d.action.cancel i _ p q hit]
    exact side k hit
  exact (side m hit.symm).symm

end
end Bloom.Plan
