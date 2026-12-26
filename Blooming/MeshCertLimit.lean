import Blooming.MeshCertClear

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Trace (Flag)
open Filter Topology
open Angular.Fan (Axes)
open Cert.Ref (bounds)
open Cert.Ref.Panel (relative U pt eval)
open Realize (prototype arm i₀ members tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}

structure Align (ℱ : Filter α) (A : α → Axes) (v : PhysicalTest.Point) : Prop where
  radial : Tendsto (fun i => (A i).R) ℱ (𝓝 (arm v))
  depth : Tendsto (fun i => (A i).D) ℱ (𝓝 (cross (U v .c) (arm v)))
  height : Tendsto (fun i => (A i).S) ℱ (𝓝 (U v .c))

variable {A : α → Axes}

theorem Align.dual (g : Align ℱ A v) (box : Cert.Brackets bounds v) :
    Tendsto (fun i => cross (A i).D (A i).S) ℱ (𝓝 (arm v)) ∧
    Tendsto (fun i => cross (A i).S (A i).R) ℱ (𝓝 (cross (U v .c) (arm v))) ∧
    Tendsto (fun i => cross (A i).R (A i).D) ℱ (𝓝 (U v .c)) := by
  have l : dot (U v .c) (arm v) = 0 := Cert.Ref.Panel.perpendicular v
  have u : dot (U v .c) (U v .c) = 1 := Realize.child_one box
  have e : dot (arm v) (arm v) = 1 := Cert.Ref.Panel.unitE v
  have r := tend_cross g.depth g.height
  rw [anti (cross _ _) _,cross_twice,l,u,zero_smul,one_smul,zero_sub,neg_neg] at r
  have s := tend_cross g.radial g.depth
  rw [cross_twice,e,dot_swap (arm v) (U v .c),l,zero_smul,one_smul,sub_zero] at s
  exact ⟨r,tend_cross g.height g.radial,s⟩

theorem Align.full (g : Align ℱ A v) (box : Cert.Brackets bounds v) :
    Tendsto (fun i => det (A i)) ℱ (𝓝 1) := by
  have h := tend_dot g.radial (g.dual box).1
  rwa [show dot (arm v) (arm v) = 1 from Cert.Ref.Panel.unitE v] at h

theorem Align.limit (g : Align ℱ A v) (box : Cert.Brackets bounds v)
    {R D S : α → ℝ} {r d h : ℝ} (hr : Tendsto R ℱ (𝓝 r)) (hd : Tendsto D ℱ (𝓝 d))
    (hh : Tendsto S ℱ (𝓝 h)) :
    Tendsto (fun i => lift (A i) ⟨R i,D i,S i⟩) ℱ (𝓝 (atMark v r d h)) := by
  obtain ⟨x,y,z⟩ := g.dual box
  have t := ((g.full box).inv₀ one_ne_zero).smul (((hr.smul x).add (hd.smul y)).add (hh.smul z))
  rw [inv_one,one_smul] at t
  exact t

variable {N : α → Nat} {P : (i : α) → Planes (N i)}

def Approaches (ℱ : Filter α) (P : (i : α) → Planes (N i)) (v : PhysicalTest.Point)
    (j : Option Flag) :=
  ∃ c : α → ℝ, (∀ᶠ i in ℱ, 0 < c i) ∧
    Tendsto (fun i => c i • real ((P i).normal (nodeFace j (N i)))) ℱ (𝓝 (U v (prototype j))) ∧
    Tendsto (fun i => c i * ((P i).offset (nodeFace j (N i)) : ℝ)) ℱ
      (𝓝 (dot (U v (prototype j)) (relative v (i₀ (prototype j)))))

theorem Approaches.clear (g : Align ℱ A v) (box : Cert.Brackets bounds v)
    {j : Option Flag} (hj : j ∈ outerList) (near : Approaches ℱ P v j)
    {r d h : ℝ} (hr : r ∈ [788,831]) (hd : d ∈ [0,8]) (hh : h ∈ [-(9/4096),0]) :
    ∀ᶠ i in ℱ, 0 < gap (P i) (nodeFace j (N i)) (lift (A i) ⟨r,d,h⟩) := by
  obtain ⟨c,hc,t,u⟩ := near
  have v0 : Tendsto (fun i => lift (A i) ⟨r,d,h⟩) ℱ (𝓝 (atMark v r d h)) :=
    g.limit box tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  have s := u.sub (tend_dot t v0)
  filter_upwards [hc,s.eventually (lt_mem_nhds (sound box hj hr hd hh))] with i p m
  simp only [dot_left,←mul_sub] at m
  exact pos_of_mul_pos_right m p.le

theorem covered {u : Face n} (e : Outer u) (t : u ≠ I) :
    ∃ j ∈ outerList, nodeFace j n = u := by
  rcases u with _ | (s|i)
  · exact ⟨none,List.mem_cons_self,rfl⟩
  · refine ⟨some s,?_,rfl⟩
    cases s <;> first
      | decide
      | exact (t rfl).elim
      | exact (e .side rfl).elim
      | exact (e .endPlane rfl).elim
      | exact (e (.data 0) rfl).elim
  · exact (e (.data i.succ) rfl).elim

def Settled (ℱ : Filter α) (P : (i : α) → Planes (N i)) (v : PhysicalTest.Point) :=
  ∀ j ∈ outerList, Approaches ℱ P v j

theorem Settled.fresh (h : Settled ℱ P v) (g : Align ℱ A v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Fresh (A i) (P i) := by
  have all : ∀ᶠ i in ℱ, ∀ j ∈ outerList,
      ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ s ∈ [-(9/4096),0],
        0 < gap (P i) (nodeFace j (N i)) (lift (A i) ⟨r,d,s⟩) := by
    apply members outerList
    intro j hj
    apply members [788,831]
    intro r hr
    apply members [0,8]
    intro d hd
    apply members [-(9/4096),0]
    intro s hs
    exact (h j hj).clear g box hj hr hd hs
  filter_upwards [all] with i z u e t
  obtain ⟨j,hj,rfl⟩ := covered e t
  exact z j hj

theorem Settled.reduced (h : Settled ℱ P v) (g : Align ℱ A v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ {f : Frame (N i)} {a κ : ℝ}, 0 < N i → f.Small a κ →
      Local (A i) (P i) f a κ → Seam (A i) (P i) →
      (test (P i) = true ↔ (P i).check = true) := by
  filter_upwards [h.fresh g box,(g.full box).eventually (lt_mem_nhds zero_lt_one)]
    with i outer pos f a κ nz small loc seam
  exact check_iff nz small (ne_of_gt pos) loc seam outer

end
end Bloom.Plan.MeshCert
