import Blooming.UniformSignShort

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

variable {X : Type} {w : X → Word} {x y : X → K} {l : X → List ℚ} {q : X → ℚ}

theorem zero_point (l : List Port) : point (.rat 0) l = .rat 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [point,readPath,show readPath childK (.rat 0) l = _ from ih];rfl

theorem Local.leaf (f : Fast w (fun a => token (x a)))
    (e : ∀ a p, childK (x a) p = .rat 0) : Local w x := by
  have h := Fast.self (key w)
  have t := f.via Prod.fst (first h)
  refine ((second h |>.eq (Fast.const [])).branch t (Fast.const (token (.rat 0)))).change ?_
  rintro ⟨a,b⟩
  induction b using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p _ =>
    dsimp only
    have n : route (l ++ [p]) ≠ [] := by
      intro e
      have := congrArg List.length e
      simp [route_size] at this
    simp [n,at_end,e,zero_point]

theorem Local.rat (f : Fast w (fun a => Binary.rational (q a))) :
    Local w (fun a => .rat (q a)) :=
  leaf ((Fast.const (mark Ctor.rat)).pair f) (fun _ _ => rfl)

theorem Local.root (f : Fast w (fun a => Binary.rational (q a))) :
    Local w (fun a => .root (q a)) :=
  leaf ((Fast.const (mark Ctor.root)).pair f) (fun _ _ => rfl)

theorem Local.zero (w : X → Word) : Local w (fun _ => .rat 0) :=
  rat (q:=fun _ => 0) (Fast.const _)

theorem Local.node (u : Fast w (fun a => token (x a)))
    (h : ∀ p, Local w (fun a => childK (x a) p)) : Local w x := by
  have b := Fast.self (key w)
  have r := route_pop (second b)
  let out (o : Option Port) (a : X × List Port) :=
    match o with
    | none => token (x a.1)
    | some p => token (point (childK (x a.1) p) a.2.dropLast)
  have ok (o) : Fast (key w) (out o) := by
    cases o with
    | none => exact u.via Prod.fst (first b)
    | some p => exact Fast.via (h p) (fun a : X × List Port => (a.1,a.2.dropLast)) ((first b).pair r.1)
  apply Fast.change (casesFast r.2 out ok)
  rintro ⟨a,l⟩
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p _ => simp [out,at_end]

theorem Local.add (a : Local w x) (b : Local w y) : Local w (fun t => (x t).add (y t)) :=
  node (Fast.const (token (.add (.rat 0) (.rat 0)))) (by
    intro p
    cases p
    · exact a
    · exact b
    · exact zero _
    · exact zero _)

theorem Local.sub (a : Local w x) (b : Local w y) : Local w (fun t => (x t).sub (y t)) :=
  node (Fast.const (token (.sub (.rat 0) (.rat 0)))) (by
    intro p
    cases p
    · exact a
    · exact b
    · exact zero _
    · exact zero _)

theorem Local.mul (a : Local w x) (b : Local w y) : Local w (fun t => (x t).mul (y t)) :=
  node (Fast.const (token (.mul (.rat 0) (.rat 0)))) (by
    intro p
    cases p
    · exact a
    · exact b
    · exact zero _
    · exact zero _)

theorem Local.inv (a : Local w x) : Local w (fun t => (x t).inv) :=
  node (Fast.const (token (.inv (.rat 0)))) (by
    intro p
    cases p
    · exact a
    · exact zero _
    · exact zero _
    · exact zero _)

namespace Scalar

theorem rat (f : Fast w (fun a => Binary.rational (q a))) (d : Dictionary w l) :
    Scalar w (fun a => .rat (q a)) l :=
  of_short (.rat f) d (fun _ => List.nil_subset _)
    ⟨_,PolynomialBound.constant 0,fun _ => Nat.le_refl _⟩

theorem root (f : Fast w (fun a => Binary.rational (q a))) (d : Dictionary w l)
    (m : ∀ a, q a ∈ l a) : Scalar w (fun a => .root (q a)) l :=
  of_short (.root f) d (fun a _ e => (List.mem_singleton.mp e).symm ▸ m a)
    ⟨_,PolynomialBound.constant 0,fun _ => Nat.le_refl _⟩

theorem fixed (q : ℚ) (d : Dictionary w l) : Scalar w (fun _ => .rat q) l :=
  rat (q:=fun _ => q) (Fast.const _) d

theorem lit (q : ℚ) (a : Scalar w x l) : Scalar w (fun _ => .rat q) l :=
  fixed q a.dict

theorem add (a : Scalar w x l) (b : Scalar w y l) :
    Scalar w (fun t => (x t).add (y t)) l := by
  refine of_short (a.localK.add b.localK) a.dict
    (fun t => List.append_subset.mpr ⟨a.cover t,b.cover t⟩) ?_
  obtain ⟨p,u,h⟩ := a.short
  obtain ⟨q,v,k⟩ := b.short
  exact ⟨_,(u.add v).add (.constant 1),fun t => Nat.succ_le_succ
    (max_le ((h t).trans (Nat.le_add_right ..)) ((k t).trans (Nat.le_add_left ..)))⟩

theorem sub (a : Scalar w x l) (b : Scalar w y l) :
    Scalar w (fun t => (x t).sub (y t)) l :=
  of_short (a.localK.sub b.localK) a.dict (a.add b).cover (a.add b).short

theorem mul (a : Scalar w x l) (b : Scalar w y l) :
    Scalar w (fun t => (x t).mul (y t)) l :=
  of_short (a.localK.mul b.localK) a.dict (a.add b).cover (a.add b).short

theorem inv (a : Scalar w x l) : Scalar w (fun t => (x t).inv) l := by
  refine of_short a.localK.inv a.dict a.cover ?_
  obtain ⟨p,u,h⟩ := a.short
  exact ⟨_,u.add (.constant 1),fun t => Nat.succ_le_succ (h t)⟩

end Scalar
end Bloom.Search.RealSpace.Radical.Uniform
