import Blooming.RawSolidPacket
import Blooming.RawSolidNormalize

namespace Bloom.Plan.Raw
open Spatial Target Pattern
variable {n : Nat} (r : Raw n)
noncomputable section

namespace Signs
variable {r} (s : r.Signs)
include s

theorem adjacent (i : Fin (n+16)) :
    0 < 1 + dot (r.plane (face i.succ)) (r.plane (face ((Pattern.tree n).parent i))) := by
  obtain ⟨hx,u,v⟩ := endpoint_spec s.positive i
  rw [← child_label,← parent_label,face_number,face_number]
  exact s.incident_forms hx u v (no_self _)

theorem child (i : Fin (n+16)) :
    dot (r.plane (face i.succ)) (real (r.pin i)) = r.level (face i.succ) := by
  obtain ⟨hx,u,_⟩ := endpoint_spec s.positive i
  rw [← child_label,face_number]
  exact s.equal hx u

theorem parent (i : Fin (n+16)) :
    dot (r.plane (face ((Pattern.tree n).parent i))) (real (r.pin i)) =
      r.level (face ((Pattern.tree n).parent i)) := by
  obtain ⟨hx,_,v⟩ := endpoint_spec s.positive i
  rw [← parent_label,face_number]
  exact s.equal hx v

def body : Solid (n+16) where
  plane i := r.plane (face i)
  offset i := r.level (face i)
  tree := Pattern.tree n
  pin i := real (r.pin i)
  unit i := s.unit (face i)
  adjacent := s.adjacent
  child := s.child
  parent := s.parent

theorem plane_eq (f : Face n) : s.body.plane (number f) = r.plane f :=
  congrArg r.plane (face_number f)

theorem offset_eq (f : Face n) : s.body.offset (number f) = r.level f :=
  congrArg r.level (face_number f)

theorem correct : Search.Represents r.packet s.body where
  tree := rfl
  pin := r.pin_value
  form f := ⟨r.factor (face f),s.factor_pos _,rfl,rfl⟩

def table : Plan.Table (n:=n) s.body where
  positive := s.positive
  fixed := rfl
  locate := r.locate
  tight x hx f hf := by rw [s.plane_eq,s.offset_eq];exact s.equal hx hf
  slack x hx f hf := by rw [s.plane_eq,s.offset_eq];exact s.strict hx hf
  pins i j := by
    have hx := (endpoint_spec s.positive i).1
    change dot (r.plane (face j)) (real (r.locate (endpoint i))) ≤ r.level (face j)
    by_cases e : face j ∈ corners (endpoint i)
    · exact (s.equal hx e).le
    exact (s.strict hx e).le

theorem input : s.body.Input := s.table.input
def shape : Plan.Shape (n:=n) s.body := s.table.shape

theorem contained (x : V) : s.body.contains x ↔
    ∀ f : Face n, dot (real (r.normal f)) x ≤ (r.offset f : ℝ) := by
  constructor
  · intro h f
    have p := h (number f)
    rw [s.plane_eq,s.offset_eq,plane_dot,level] at p
    exact (mul_le_mul_iff_right₀ (s.factor_pos f)).mp p
  intro h j
  change dot (r.plane (face j)) x ≤ r.level (face j)
  rw [plane_dot,level]
  exact mul_le_mul_of_nonneg_left (h _) (s.factor_pos _).le

theorem listed (p : V) :
    p ∈ (vertices n).map (real ∘ r.locate) ↔ s.body.vertex p := s.table.exact_vertices p

end Signs
end
end Bloom.Plan.Raw
