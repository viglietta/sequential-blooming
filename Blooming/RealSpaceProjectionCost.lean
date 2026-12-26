import Blooming.RealSpacePathCost
namespace Bloom.Search.RealSpace.Budget
variable {n : Nat} {r : Packet n} {k l : Nat}

def Stage (r : Packet n) (xs : List Row) (k : Nat) :=
  ∀ a ∈ xs, Aff r a.form k ∧ a.gate = []

theorem gap (x : Lift) (h : Path r x k) (g : Face n) :
    Aff r (RealSpace.gap r x g) (k+4) :=
  ((Aff.of (h.1.mul (.c (.input _)))).up (by omega : k+1 ≤ k+3)).sub
    (h.2.inner (.normal g))

theorem surface (m : Mode) (s : Pose n) (i : Fin n) (f : Face n) :
    Stage r (RealSpace.surface r m f (localPoint r s i f)) (13+16*n+5) := by
  have h (g : Face n) := gap _ (Path.localPoint (r:=r) s i f) g
  simp only [Stage,RealSpace.surface,List.forall_mem_cons,List.forall_mem_map,
    List.mem_finRange,true_implies]
  exact ⟨⟨((Aff.of .z).sub (h f)).up (by omega),rfl⟩,fun g => ⟨(h g).up (by omega),rfl⟩⟩

theorem signed {a : Form} (p : Aff r a k) :
    ∀ u ∈ RealSpace.signed a, Stage r u (k+1) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|h
  · exact fun _ he => by rw [List.mem_singleton] at he;subst_vars;exact ⟨p.up (by omega),rfl⟩
  rw [List.mem_singleton] at h
  subst u
  exact fun _ he => by rw [List.mem_singleton] at he;subst_vars;exact ⟨(Aff.of .z).sub p,rfl⟩

theorem distinction (m : Mode) (s : Pose n) (i : Fin n) (f g : Face n) :
    ∀ u ∈ RealSpace.distinction r m s i f g, Stage r u (13+16*n+5) := by
  cases m with
  | weak => by_cases e : f = g <;> simp [RealSpace.distinction,e,Stage]
  | strict =>
    rw [RealSpace.distinction]
    split
    · have l := Path.earlier (r:=r) s i f
      have k := Path.earlier (r:=r) s i g
      have h : Vec r (delta (earlier r s i f) (earlier r s i g)) (13+16*n+4) :=
        ((l.2.mul k.1).sub (k.2.mul l.1)).up (by omega)
      simp only [differs,List.forall_mem_append]
      exact ⟨⟨signed h.1,signed h.2.1⟩,signed h.2.2⟩
    simp

def Guards (r : Packet n) (xs : List Row) (k l : Nat) :=
  ∀ a ∈ xs, Aff r a.form k ∧ a.gate.length ≤ l ∧ ∀ g ∈ a.gate, Expr r g.2 k

theorem initial (m : Mode) (s : Pose n) (i : Fin n) {xs : List Row}
    (h : xs ∈ raw r m s i) : Guards r xs (13+16*n+5) 0 := by
  obtain ⟨f,g,e⟩ := (mem_raw ..).mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
  have ok : Stage r (RealSpace.surface r m f (localPoint r s i f) ++
      RealSpace.surface r m g (localPoint r s i g) ++ a) (13+16*n+5) := by
    simp only [Stage,List.forall_mem_append]
    exact ⟨⟨surface m s i f,surface m s i g⟩,distinction m s i f g a ha⟩
  intro u hu
  obtain ⟨p,w⟩ := ok u hu
  exact ⟨p,by simp [w]⟩

theorem Guards.step {xs : List Row} (h : Guards r xs k l) :
    Guards r (eliminate xs) (k+2) (l+l+2) := by
  simp only [Guards,eliminate,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap]
  constructor
  · intro a ha
    obtain ⟨p,L,u⟩ := h a ha
    refine ⟨p.drop.up (by omega),?_,?_⟩
    · simp only [Row.vanish,List.length_cons];omega
    simp only [Row.vanish,List.forall_mem_cons]
    exact ⟨p.1.up (by omega),fun g hg => (u g hg).up (by omega)⟩
  intro a ha b hb
  obtain ⟨p,L,u⟩ := h a ha
  obtain ⟨q,J,v⟩ := h b hb
  refine ⟨(q.drop.mul p.1).sub (p.drop.mul q.1),?_,?_⟩
  · simp only [Row.combine,List.length_cons,List.length_append];omega
  simp only [Row.combine,List.forall_mem_cons,List.forall_mem_append]
  exact ⟨p.1.up (by omega),q.1.up (by omega),fun g hg => (u g hg).up (by omega),
    fun g hg => (v g hg).up (by omega)⟩

def RowCost (r : Packet n) (a : Test) :=
  Expr r a.value (24+16*n) ∧ a.gate.length ≤ 14 ∧ ∀ g ∈ a.gate, Expr r g.2 (24+16*n)

theorem generated (m : Mode) (s : Pose n) (i : Fin n) {xs : List Test}
    (h : xs ∈ systems r m s i) : ∀ u ∈ xs, RowCost r u := by
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨p,l,e⟩ := (initial m s i hy).step.step.step a ha
  exact ⟨p.2.2.2.up (by omega),l,fun g hg => (e g hg).up (by omega)⟩

end Bloom.Search.RealSpace.Budget
