import Blooming.RawSolidData

namespace Bloom.Plan.Raw
open Spatial Target Pattern
variable {n : Nat} (r : Raw n)

def endpoint (i : Fin (n+16)) : Triple n :=
  ((vertices n).find? (fun x => decide (readIdx i ∈ incident x))).getD (H,H,H)

def pin (i : Fin (n+16)) := r.locate (endpoint i)

def component (p : PointQ) (i : Fin 3) : ℚ :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

def data : Search.Table (n+16)
  | .inl (f,i) => component (r.normal (face f)) i
  | .inr (.inl f) => r.offset (face f)
  | .inr (.inr (j,i)) => component (r.pin j) i

def packet : Search.Packet (n+16) := ⟨r.data,Pattern.tree n⟩

theorem endpoint_spec (pos : 0 < n) (i : Fin (n+16)) :
    endpoint i ∈ vertices n ∧
    some (readIdx i) ∈ corners (endpoint i) ∧
    Pattern.parent (readIdx i) ∈ corners (endpoint i) := by
  obtain ⟨x,hx,a,b⟩ := corner_kept pos (readIdx i)
  unfold endpoint
  cases p : (vertices n).find? (fun z => decide (readIdx i ∈ incident z)) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp p x hx)
      (decide_eq_true ((incident_iff x _).mpr ⟨a,b⟩)))
  | some y =>
    have h := List.find?_some p
    exact ⟨List.mem_of_find?_eq_some p,
      (incident_iff y _).mp (of_decide_eq_true h)⟩

theorem child_label (i : Fin (n+16)) : number (some (readIdx i)) = i.succ := by
  simp [number]

theorem parent_label (i : Fin (n+16)) :
    number (Pattern.parent (readIdx i)) = (Pattern.tree n).parent i := rfl

@[simp] theorem form_value (f : Fin (n+17)) :
    Search.fromTable r.packet.data f = real (r.normal (face f)) := rfl

@[simp] theorem bound_value (f : Fin (n+17)) :
    Search.fromOffset r.packet.data f = (r.offset (face f) : ℝ) := rfl

@[simp] theorem pin_value (i : Fin (n+16)) :
    Search.fromPin r.packet.data i = real (r.pin i) := rfl

end Bloom.Plan.Raw
