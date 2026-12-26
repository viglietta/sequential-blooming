import Blooming.RealSpaceAxial

namespace Bloom.Search.RealSpace
open Spatial

variable {n : Nat}
def rest (s : Pose n) (j : Fin n) := if s j then P.o else P.z

def back (s : Pose n) (i j : Fin n) :=
  P.z.sub (if j = i then (if s i then P.o.sub .T else .T) else rest s j)

def push (r : Packet n) (s : Pose n) : List (Fin n) → Lift → Lift
  | [], x => x
  | j :: js, x => (push r s js x).move (pinCode r.data j) (axisCode r j) (rest s j)

def pull (r : Packet n) (s : Pose n) (i : Fin n) : List (Fin n) → Lift → Lift
  | [], x => x
  | j :: js, x => pull r s i js (x.move (pinCode r.data j) (axisCode r j) (back s i j))

def localPoint (r : Packet n) (s : Pose n) (i : Fin n) (f : Face n) :=
  pull r s i (r.tree.path f) .start

def earlier (r : Packet n) (s : Pose n) (i : Fin n) (f : Face n) :=
  push r s (r.tree.path f) (localPoint r s i f)

variable {r : Packet n} {D : Solid n} (rep : Represents r D)
variable (s : Pose n) (i : Fin n)

theorem rest_val (j : Fin n) (t : Time) :
    (rest s j).val t = (time.rest s j).val := by
  cases h : s j <;> simp [rest,Clock.rest,h,P.z,P.o,P.val,K.val] <;> rfl

theorem back_val (j : Fin n) (t : Time) :
    (back s i j).val t = -(time.sweep s i t j).val := by
  by_cases h : j = i
  · subst j
    cases e : s i <;> simp [back,Clock.sweep,e,P.z,P.o,P.val,K.val,
      show (time.rev t).val = 1-t.val by rfl]
  simp [back,Clock.sweep,h,P.z,P.val,K.val,rest_val]

theorem rest_deg (j : Fin n) : (rest s j).deg = 0 := by
  cases e : s j <;> simp [rest,e,P.o,P.z,P.deg]

theorem back_deg (j : Fin n) : (back s i j).deg ≤ if j = i then 1 else 0 := by
  by_cases h : j = i
  · cases e : s i <;> simp [back,e,h,P.o,P.z,P.deg]
  simp [back,h,P.z,P.deg,rest_deg]

theorem push_bound (js : List (Fin n)) {x : Lift} {k : Nat} (h : x.Bound k) :
    (push r s js x).Bound k := by
  induction js with
  | nil => exact h
  | cons j js ih =>
    simpa only [push,Nat.mul_zero,Nat.zero_add] using
      ih.move (pinCode r.data j) (axisCode r j) (rest_deg s j).le

theorem pull_bound (js : List (Fin n)) (e : js.Nodup) {x : Lift} {k : Nat} (h : x.Bound k) :
    (pull r s i js x).Bound ((if i ∈ js then 2 else 0)+k) := by
  induction js generalizing x k with
  | nil => simpa [pull]
  | cons j js ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp e
    have u := ih d (h.move (pinCode r.data j) (axisCode r j) (back_deg s i j))
    by_cases a : j = i
    · subst j; simpa [ne,pull] using u
    simpa [pull,a,Ne.symm a] using u

def cost (r : Packet n) (i : Fin n) (f : Face n) :=
  if i ∈ r.tree.path f then 2 else 0

theorem local_bound (r : Packet n) (f : Face n) :
    (localPoint r s i f).Bound (cost r i f) :=
  pull_bound s i _ (r.tree.once f) Lift.start_bound

theorem earlier_bound (r : Packet n) (f : Face n) :
    (earlier r s i f).Bound (cost r i f) :=
  push_bound s _ (local_bound s i r f)

include rep
theorem push_at (js : List (Fin n)) {x : Lift} {v p : V} {t : Time} (h : x.At t v p) :
    (push r s js x).At t v (D.action.place (time.rest s) js p) := by
  induction js with
  | nil => exact h
  | cons j js ih =>
    have u := Lift.move_at ih (pinCode r.data j) (axisCode r j) (rest s j)
    have e : (pinCode r.data j).val = D.pin j := rep.pin j
    rw [e,axis_ok rep,rest_val] at u
    exact u

theorem pull_at (js : List (Fin n)) {x : Lift} {v p : V} {t : Time} (h : x.At t v p) :
    ∃ a, (pull r s i js x).At t v a ∧ D.action.place (time.sweep s i t) js a = p := by
  induction js generalizing x p with
  | nil => exact ⟨p,h,rfl⟩
  | cons j js ih =>
    have u := Lift.move_at h (pinCode r.data j) (axisCode r j) (back s i j)
    have e : (pinCode r.data j).val = D.pin j := rep.pin j
    rw [e,axis_ok rep,back_val] at u
    obtain ⟨a,ha,he⟩ := ih u
    refine ⟨a,ha,?_⟩
    change D.pin j + turn (D.hinge j).w (time.sweep s i t j).val
      (D.action.place (time.sweep s i t) js a - D.pin j) = p
    rw [he,add_sub_cancel_left,turn_back,add_sub_cancel]

theorem probe (f : Face n) (t : Time) (v : V) :
    ∃ p, (localPoint r s i f).At t v p ∧
      D.action.place (time.sweep s i t) (D.tree.path f) p = v ∧
      (earlier r s i f).At t v (D.action.place (time.rest s) (D.tree.path f) p) := by
  obtain ⟨p,h,hp⟩ := pull_at rep s i (r.tree.path f) (Lift.start_at t v)
  have e := push_at rep s (r.tree.path f) h
  rw [rep.tree] at hp
  conv at e => arg 4; rw [rep.tree]
  exact ⟨p,h,hp,e⟩

end Bloom.Search.RealSpace
