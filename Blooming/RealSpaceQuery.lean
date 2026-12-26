import Blooming.RealSpaceContact
namespace Bloom.Search.RealSpace
open Spatial

variable {n : Nat}
def clauses (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) (f g : Face n) :=
  (distinction r m s i f g).map fun a =>
    surface r m f (localPoint r s i f) ++ surface r m g (localPoint r s i g) ++ a

def raw (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :=
  (List.finRange (n+1)).flatMap fun f =>
    (List.finRange (n+1)).flatMap fun g => clauses r m s i f g

theorem mem_raw (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) (u : List Row) :
    u ∈ raw r m s i ↔ ∃ f g, u ∈ clauses r m s i f g := by simp [raw]

variable {r : Packet n} {D : Solid n}
theorem pair_ok (rep : Represents r D) (m : Mode) (s : Pose n) (i : Fin n) (f g : Face n)
    (v p q : V) (t : Time)
    (a : (localPoint r s i f).At t v p)
    (b : world D (time.sweep s i t) f p = v)
    (c : (earlier r s i f).At t v (world D (time.rest s) f p))
    (a' : (localPoint r s i g).At t v q)
    (b' : world D (time.sweep s i t) g q = v)
    (c' : (earlier r s i g).At t v (world D (time.rest s) g q)) :
    Any (clauses r m s i f g) t v ↔
      fits D m f p ∧ fits D m g q ∧
        before m f g (world D (time.rest s) f p) (world D (time.rest s) g q) := by
  rw [← distinction_ok rep m c c' (b.trans b'.symm),← surface_ok rep a,
    ← surface_ok rep a']
  simp only [Any,clauses,List.mem_map]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,w⟩
    simp only [Accept,List.forall_mem_append] at w
    obtain ⟨⟨p,q⟩,h⟩ := w
    exact ⟨p,q,u,hu,h⟩
  rintro ⟨p,q,u,hu,h⟩
  refine ⟨_,⟨u,hu,rfl⟩,?_⟩
  simp only [Accept,List.forall_mem_append]
  exact ⟨⟨p,q⟩,h⟩

theorem raw_ok (rep : Represents r D) (m : Mode) (s : Pose n) (i : Fin n) (t : Time) :
    (∃ v, Any (raw r m s i) t v) ↔ ∃ p q, Violation D m s i t p q := by
  constructor
  · rintro ⟨v,u,hu,h⟩
    obtain ⟨f,g,hfg⟩ := (mem_raw ..).mp hu
    obtain ⟨p,a,b,c⟩ := probe rep s i f t v
    obtain ⟨q,d,e,z⟩ := probe rep s i g t v
    obtain ⟨l,k,h'⟩ := (pair_ok rep m s i f g v p q t a b c d e z).mp ⟨u,hfg,h⟩
    exact ⟨⟨f,p,l.1⟩,⟨g,q,k.1⟩,l,k,h',b.trans e.symm⟩
  rintro ⟨p,q,l,k,e,hit⟩
  let v := D.motion.place (time.sweep s i t) p
  obtain ⟨u,a,b,c⟩ := probe rep s i p.face t v
  obtain ⟨w,d,h,z⟩ := probe rep s i q.face t v
  have up : u = p.p := (D.action.inject _ (D.tree.path p.face) _ _).mp b
  have wq : w = q.p := (D.action.inject _ (D.tree.path q.face) _ _).mp (h.trans hit)
  subst u w
  obtain ⟨y,hy,e'⟩ := (pair_ok rep m s i p.face q.face v p.p q.p t a b c d h z).mpr
    ⟨l,k,e⟩
  exact ⟨v,y,(mem_raw ..).mpr ⟨_,_,hy⟩,e'⟩

theorem raw_bound (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) (u : List Row)
    (hu : u ∈ raw r m s i) : Bound u 2 ∧ u.length ≤ 2*n+5 := by
  obtain ⟨f,g,e⟩ := (mem_raw ..).mp hu
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨p,q⟩ := distinction_bound r m s i f g a h
  constructor
  · have small (j : Face n) : cost r i j ≤ 2 := by unfold cost; split <;> omega
    simp only [Bound,List.forall_mem_append]
    exact ⟨⟨surface_bound _ _ _ (local_bound ..) (small f),
      surface_bound _ _ _ (local_bound ..) (small g)⟩,p⟩
  simp only [List.length_append,surface_size]
  omega

private theorem flat_cap {A B : Type} {k : Nat} (xs : List A) (f : A → List B)
    (p : ∀ a, (f a).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have q := p a
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem raw_size (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :
    (raw r m s i).length ≤ (n+1)*((n+1)*6) := by
  have h (f g : Face n) : (clauses r m s i f g).length ≤ 6 := by
    rw [clauses,List.length_map]
    cases m <;> rw [distinction] <;> split <;> simp [differs,signed]
  have p (f : Face n) := flat_cap (List.finRange (n+1)) (clauses r m s i f) (h f)
  simp only [List.length_finRange] at p
  simpa only [raw,List.length_finRange] using
    flat_cap (List.finRange (n+1)) (fun f => (List.finRange (n+1)).flatMap
      (clauses r m s i f)) p

end Bloom.Search.RealSpace
