import Blooming.CornerFinishNodes

namespace Bloom.Realize
noncomputable section
open Trace (Flag)
open Filter Topology Spatial
open PhysicalTest (Point)
open Cert.Ref
open Cert.Ref.Panel (pt relative eval U)
variable {α : Type} {ℱ : Filter α} {v : Point}

def cap_last (f : Face) := if f = .Z then 15 else i₂ f

theorem selected_cap {f : Face} (h : f = .T ∨ f = .Z) :
    fits f (i₀ f) ∧ fits f (i₁ f) ∧ fits f (cap_last f) ∧
    far f < 24 ∧ far f ∈ strictRows f ∧ f ≠ .P ∧
    (family.find? (fun g => far f ∈ cycle g)) = none := by
  rcases h with rfl|rfl <;> decide

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem cap_away {v : Point} (box : Cert.Brackets bounds v) {f : Face} (m : f = .T ∨ f = .Z) :
    let x := relative v (i₀ f)
    let c := cross (relative v (i₁ f)-x) (relative v (cap_last f)-x)
    dir c = U v f ∧ dot c (relative v (far f)-x) < 0 := by
  obtain ⟨h₀,h₁,h₂,_,f0,f1,no⟩ := selected_cap m
  obtain ⟨p,_,s⟩ := Cert.Ref.support Cert.realRoot box f (by cases f <;> decide)
  have a := p f1

  have e := s (far f) f0
  rw [slack,no] at e
  have eq (k : Nat) (l : k ∈ cycle f) :
      dot (pt v (plane f).N) (pt v (node k)) = eval v (plane f).B :=
    planar Cert.realRoot box l
  simp only [relative,sub_sub_sub_cancel_right,U,Panel.unit_pt]
  apply nominal_dir
  · by_cases z : f = .Z
    · subst f
      rw [orientation,ite_eq_left rfl] at a
      exact a
    rw [orientation,ite_eq_right z] at a
    rw [cap_last,ite_eq_right z]
    exact a
  · rw [Solid.dot_diff,eq _ h₁.2.1,eq _ h₀.2.1,sub_self]
  · rw [Solid.dot_diff,eq _ h₂.2.1,eq _ h₀.2.1,sub_self]
  · rw [Solid.dot_diff,eq _ h₀.2.1]
    have y : 0 < eval v (plane f).B - dot (pt v (plane f).N) (pt v (node (far f))) := e
    linarith only [y]

theorem cap_normal {F : α → Data} (corn : Corners ℱ F v) (box : Cert.Brackets bounds v)
    {f : Face} (h : f = .T ∨ f = .Z) : Tendsto (fun i => (F i).plane (flag f)) ℱ (𝓝 (U v f)) := by
  obtain ⟨u,a,b,j,_⟩ := selected_cap h
  obtain ⟨dir,p⟩ := cap_away box h
  have off (D : Data) (k : Nat) (l : fits f k) :
      dot (D.plane (flag f)) (D.node k) = D.body.offset (D.number (flag f)) :=
    (support D l.2.2).2
  refine normal_limit dir p ((corn _ a.1).sub (corn _ u.1)) ((corn _ b.1).sub (corn _ u.1))
    ((corn _ j).sub (corn _ u.1)) (fun i => (F i).body.unit _) ?_ ?_ ?_
  · exact fun i => by rw [Solid.dot_diff,off _ _ a,off _ _ u,sub_self]
  · exact fun i => by rw [Solid.dot_diff,off _ _ b,off _ _ u,sub_self]
  · intro i
    rw [Solid.dot_diff,off _ _ u]
    exact sub_nonpos.mpr ((F i).table.valid (Pattern.core_mem ..) _)

end
end Bloom.Realize
