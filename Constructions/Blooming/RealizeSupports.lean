import Blooming.RealizeNormals

namespace Bloom.Realize
noncomputable section
open Trace (Flag)
open Filter Topology Spatial
open PhysicalTest (Point)
open Cert.Ref
open Cert.Ref.Panel (pt relative eval U)

def main (f : Face) := f ∈ [Face.H,.A,.B,.C,.D,.E,.G,.a,.b,.d]
instance (f : Face) : Decidable (main f) := by unfold main;infer_instance

def i₀ (f : Face) := (cycle f)[0]?.getD 0
def i₁ (f : Face) := (cycle f)[1]?.getD 0
def i₂ (f : Face) := (cycle f)[2]?.getD 0
def far (f : Face) := if f ∈ [Face.H,.B,.a] then 13 else 0

def fits (f : Face) (k : Nat) := k < 24 ∧ k ∈ cycle f ∧ on (flag f) k
instance (f : Face) (k : Nat) : Decidable (fits f k) := by unfold fits;infer_instance

theorem selected {f : Face} (h : main f) :
    fits f (i₀ f) ∧ fits f (i₁ f) ∧ fits f (i₂ f) ∧
    far f < 24 ∧ far f ∈ strictRows f ∧ f ≠ .P ∧ f ≠ .Z ∧
    (family.find? (fun g => far f ∈ cycle g)) = none := by
  cases f <;> first | decide | exact False.elim ((by decide : ¬main _) h)

theorem outside {v : Point} (box : Cert.Brackets bounds v) {f : Face} (m : main f) :
    let x := relative v (i₀ f)
    let c := cross (relative v (i₁ f)-x) (relative v (i₂ f)-x)
    dir c = U v f ∧ dot c (relative v (far f)-x) < 0 := by
  obtain ⟨h₀,h₁,h₂,_,f0,f1,f2,no⟩ := selected m
  obtain ⟨p,_,s⟩ := Cert.Ref.support Cert.realRoot box f (by cases f <;> decide)
  have a := p f1
  rw [orientation,ite_eq_right f2] at a
  have e := s (far f) f0
  rw [slack,no] at e
  have eq (k : Nat) (l : k ∈ cycle f) :
      dot (pt v (plane f).N) (pt v (node k)) = eval v (plane f).B :=
    planar Cert.realRoot box l
  simp only [relative,sub_sub_sub_cancel_right,U,Panel.unit_pt]
  apply nominal_dir
  · exact a
  · rw [Solid.dot_diff,eq _ h₁.2.1,eq _ h₀.2.1,sub_self]
  · rw [Solid.dot_diff,eq _ h₂.2.1,eq _ h₀.2.1,sub_self]
  · rw [Solid.dot_diff,eq _ h₀.2.1]
    have y : 0 < eval v (plane f).B - dot (pt v (plane f).N) (pt v (node (far f))) := e
    linarith only [y]

def Data.number (D : Data) (j : Option Flag) := Pattern.number (n:=D.n) (j.map Sum.inl)
def Data.plane (D : Data) (j : Option Flag) := D.body.plane (D.number j)

variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

def Corners (ℱ : Filter α) (F : α → Data) (v : Point) :=
  ∀ k < 24, Tendsto (fun i => (F i).node k) ℱ (𝓝 (relative v k))

theorem Corners.normal (corn : Corners ℱ F v) (box : Cert.Brackets bounds v)
    {f : Face} (h : main f) : Tendsto (fun i => (F i).plane (flag f)) ℱ (𝓝 (U v f)) := by
  obtain ⟨u,a,b,j,_⟩ := selected h
  obtain ⟨dir,p⟩ := outside box h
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
