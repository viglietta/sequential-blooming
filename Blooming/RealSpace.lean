import Blooming.RealSpaceQuery

namespace Bloom.Search.RealSpace
open Spatial

structure Test where
  gate : List (Check × P)
  strict : Bool
  value : P

def Test.holds (u : Test) (t : Time) :=
  (∀ g ∈ u.gate, g.1.run (g.2.val t)) → Good u.strict (u.value.val t)

def Test.small (u : Test) :=
  u.value.deg ≤ 16 ∧ ∀ g ∈ u.gate, g.2.deg ≤ 16

def project (a : Row) : Test := ⟨a.gate,a.strict,a.form.d⟩
def block (xs : List Row) := (reduce xs).map project

def Sat (qs : List (List Test)) : Prop :=
  ∃ q ∈ qs, ∃ t : Time, ∀ u ∈ q, u.holds t

variable {n : Nat}
def systems (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :=
  (raw r m s i).map block

theorem block_ok (xs : List Row) (t : Time) :
    (∀ u ∈ block xs, u.holds t) ↔ ∃ v, Accept xs t v := by
  rw [← reduce_ok]
  simp only [block,List.forall_mem_map,Test.holds,project,Accept,Row.holds,Row.live,Form.val_zero]

variable {r : Packet n} {D : Solid n}
theorem illegal_iff (rep : Represents r D) (m : Mode) (s : Pose n) (i : Fin n) :
    ¬ legal D m s i ↔ Sat (systems r m s i) := by
  rw [witness_iff]
  simp only [← raw_ok rep,Any,Sat,systems,List.mem_map]
  constructor
  · rintro ⟨t,v,u,hu,h⟩
    exact ⟨block u,⟨u,hu,rfl⟩,t,(block_ok u t).mpr ⟨v,h⟩⟩
  rintro ⟨_,⟨u,hu,rfl⟩,t,h⟩
  obtain ⟨v,hv⟩ := (block_ok u t).mp h
  exact ⟨t,v,u,hu,hv⟩

theorem strict_iff (rep : Represents r D) (s : Pose n) (i : Fin n) :
    ¬ D.motion.Strict s i ↔ Sat (systems r .strict s i) := illegal_iff rep .strict s i

theorem weak_iff (rep : Represents r D) (s : Pose n) (i : Fin n) :
    ¬ D.motion.Weak s i ↔ Sat (systems r .weak s i) := illegal_iff rep .weak s i

theorem width_mono {a b : Nat} (h : a ≤ b) : width a ≤ width b :=
  Nat.add_le_add h (Nat.mul_le_mul h h)

theorem bounds (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :
    (systems r m s i).length ≤ (n+1)*((n+1)*6) ∧
    ∀ q ∈ systems r m s i, q.length ≤ width (width (width (2*n+5))) ∧
      ∀ u ∈ q, u.small := by
  rw [systems,List.length_map]
  refine ⟨raw_size ..,?_⟩
  intro q hq
  obtain ⟨xs,h,rfl⟩ := List.mem_map.mp hq
  obtain ⟨d,l⟩ := raw_bound _ _ _ _ _ h
  rw [block,List.length_map,length_reduce]
  refine ⟨width_mono (width_mono (width_mono l)),?_⟩
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  have g := d.project _ ha
  exact ⟨g.1.2.2.2,g.2⟩

end Bloom.Search.RealSpace
