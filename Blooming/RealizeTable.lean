import Blooming.RealizeCore

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Cert.Ref
abbrev route (f : Face) := Pattern.fixedRoute (tag f)
def reducePath (l : List Flag) := (l.filter (· != .R)).map oldFace

def RouteOK (f : Face) :=
  reducePath (route f) = (path f).reverse ∧ (∀ i ∈ route f, used i)
instance (f : Face) : Decidable (RouteOK f) := by unfold RouteOK;infer_instance

def sx (r : Test) := if r.reverse then r.j else r.i
def sy (r : Test) := if r.reverse then r.i else r.j
def targets (r : Test) :=
  (r.polygon[0]?.getD 0)::(r.polygon[1]?.getD 0)::(r.polygon[2]?.getD 0)::r.polygon.drop 3
def valid (f : Face) (k : Nat) := k < 24 ∧ on (some (tag f)) k
instance (f : Face) (k : Nat) : Decidable (valid f k) := by unfold valid;infer_instance

def Align (r : Test) (f : Face) :=
  RouteOK f ∧ ∀ i ∈ route f, i ≠ .R →
    flag (oldFace i) = some i ∧ (oldFace i = r.moving ∨ oldFace i ∈ r.others)
instance (r : Test) (f : Face) : Decidable (Align r f) := by unfold Align;infer_instance

def Checked (r : Test) :=
  tag r.src ≠ tag r.dst ∧ 0 < r.p ∧ r.p < r.q ∧
  Align r r.src ∧ Align r r.dst ∧
  valid r.src (sx r) ∧ valid r.src (sy r) ∧
  ∀ k ∈ targets r, valid r.dst k
instance (r : Test) : Decidable (Checked r) := by unfold Checked;infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem table : ∀ r ∈ tests, Checked r := by decide +kernel

theorem old_of_used {i : Flag} (h : used i) (v : i ≠ .R) :
    flag (oldFace i) = some i := by
  cases i <;> first | rfl | exact False.elim (v rfl) | exact False.elim ((by decide : ¬used _) h)

theorem axis_range (i : Flag) :
    i = .R ∨ pivot i < 24 := by
  cases i <;> decide

theorem applies {r : Test} {σ : Settings} {i j : Flag} {f : Face}
    (e : r.applies σ i = true) (a : Align r f) (m : j ∈ route f)
    (ne : j ≠ .R) :
    (oldFace j = r.moving ∧ j = i) ∨
    (oldFace j ≠ r.moving ∧ j ≠ i ∧ σ j = decide (oldFace j ∈ r.flat)) := by
  obtain ⟨l,u⟩ := a.2 j m ne
  obtain ⟨g,b⟩ := Bool.and_eq_true _ _ |>.mp e
  have p : flag r.moving = some i := eq_of_beq g
  rcases u with eq|o
  · rw [eq,p] at l
    exact .inl ⟨eq,(Option.some.inj l).symm⟩
  · have k := List.all_eq_true.mp b (oldFace j) o
    rw [l] at k
    have v : oldFace j ≠ r.moving := by
      simpa using (List.mem_filter.mp o).2
    have z : j ≠ i := by
      intro h
      have w : ∀ r : Face, ∀ i, flag r = some i → oldFace i = r := by
        intro t s
        cases t <;> simp [flag] <;> intro z <;> subst s <;> rfl
      exact v (h.symm ▸ w _ _ p)
    exact .inr ⟨v,z,eq_of_beq k⟩

end
end Bloom.Realize
