import Blooming.RealizeBounded
import Blooming.AngularSmallLimit

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

open Angular.Fan
open Cert.Ref.Panel (U)

variable {t : α → ℝ} {S : α → V}

def Strips (ℱ : Filter α) (F : α → Data) (t : α → ℝ) (S : α → V) :=
  ∀ᶠ i in ℱ, ∃ n : Nat, ∃ r : Plan.Raw n, ∃ s : r.Signs,
    ∃ f : Mesh.Frame n, ∃ a : Axes, ∃ δ, F i = data s ∧
      Matches a r f (Scale.kappa (t i)) ∧ f.Small δ (Scale.kappa (t i)) ∧ a.S = S i

theorem Strips.child (strip : Strips ℱ F t S) (box : Cert.Brackets bounds v)
    (h : Tendsto S ℱ (𝓝 (U v .c))) :
    Tendsto (fun i => (F i).plane (some .Q)) ℱ (𝓝 (U v .c)) := by
  have nz : U v .c ≠ 0 := by
    intro e
    have g := child_one box
    simp [e,Spatial.sq,dot] at g
  have lim := tend_dir h nz
  rw [unit_dir (child_one box)] at lim
  apply lim.congr'
  filter_upwards [strip] with i p
  obtain ⟨n,r,s,f,a,δ,e,m,_,u⟩ := p
  rw [e,← u]
  change dir a.S = s.body.plane (Pattern.number (Pattern.label .Q))
  rw [s.plane_eq]
  exact (m.panel 0 (by omega)).eq.symm

theorem Strips.tail (strip : Strips ℱ F t S) (box : Cert.Brackets bounds v)
    (c : Corners ℱ F v) (sc : Tendsto t ℱ (𝓝 0)) :
    Tendsto (fun i => budget (F i).body (F i).tail) ℱ (𝓝 0) := by
  apply vanishes (R:=15000) sc
  filter_upwards [strip,c.bounded box] with i p u
  obtain ⟨n,r,s,f,a,δ,e,m,h,_⟩ := p
  refine ⟨n,r,s,f,a,δ,e,m,h,?_⟩
  rw [e] at u
  intro j
  obtain ⟨_,_,k⟩ := s.input.hinges j
  exact u _ (k _ (.inl rfl)).1.1

theorem Strips.uniform (strip : Strips ℱ F t S)
    (box : Cert.Brackets bounds v) (sc : Tendsto t ℱ (𝓝 0))
    (h : Legacy ℱ F v)
    (ends : ∀ j ∈ [26,27,28,29], Tendsto (fun i => (F i).node j) ℱ (𝓝 (atCorner v j)))
    (split : Tendsto (fun i => (F i).plane (some .V)) ℱ (𝓝 (middle v)))
    (base : Tendsto S ℱ (𝓝 (U v .c))) : ∀ᶠ i in ℱ, Uniform (F i) :=
  (h.fan box ends split (strip.child box base) (strip.tail box h.corners sc)).uniform box

end
end Bloom.Realize
