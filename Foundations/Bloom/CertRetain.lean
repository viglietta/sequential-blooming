import Bloom.CertIncidence

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep
open V

variable (sqrt : Root K) {vals : Param → K}

private theorem anchor_ok (f : Face) : fixes f (anchor f) = true := by
  cases f <;> decide +kernel

private theorem perpendicular (params : Brackets bounds vals) {f : Face} {i j : Nat}
    (hi : i ∈ cycle f) (hj : j ∈ cycle f) :
    dot (Expr.point sqrt vals (unit (plane f).N))
      (Expr.point sqrt vals (node i) - Expr.point sqrt vals (node j)) = 0 := by
  let n := Expr.point sqrt vals (plane f).N
  let e := Expr.eval sqrt vals (1 / norm (plane f).N)
  have h : Expr.point sqrt vals (unit (plane f).N) = scale e n := rfl
  rw [h,Leaf.linear]
  have eq (u : V K) : dot (scale e n) u = e*dot n u := by
    simp only [dot,scale]
    grind
  rw [eq,eq]
  unfold n
  have a := planar sqrt params hi
  have b := planar sqrt params hj
  unfold On at a b
  rw [a,b]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem perp_cross (a : K) (u v x : V K) (hu : dot u x = 0) (hv : dot v x = 0) :
    cross (scale a (cross u v)) x = ⟨0,0,0⟩ := by
  have e : cross (scale a (cross u v)) x = scale a (scale (dot u x) v - scale (dot v x) u) := by
    simp only [dot,cross,scale,sub_eq,V.mk.injEq]
    grind
  rw [e,hu,hv]
  simp only [scale,sub_eq,V.mk.injEq]
  grind

theorem axis_of_incidence (params : Brackets bounds vals) {f : Face} {i : Nat}
    (h₁ : On sqrt vals (plane f) (node i)) (h₂ : On sqrt vals (plane (parent f)) (node i)) :
    cross (vector sqrt vals f) (Expr.point sqrt vals (node i) - origin sqrt vals f) = ⟨0,0,0⟩ := by
  obtain ⟨a1,a2⟩ := _root_.of_decide_eq_true (anchor_ok f)
  have both (g : Face) (h : On sqrt vals (plane g) (node i)) (e : anchor f ∈ cycle g) :
      dot (Expr.point sqrt vals (unit (plane g).N))
        (Expr.point sqrt vals (node i) - origin sqrt vals f) = 0 := by
    let n := Expr.point sqrt vals (plane g).N
    let t := Expr.eval sqrt vals (1 / norm (plane g).N)
    have eq (u : V K) : dot (scale t n) u = t*dot n u := by simp only [dot,scale]; grind
    change dot (scale t n) _ = 0
    rw [Leaf.linear,eq,eq]
    have a := planar sqrt params e
    unfold n origin
    unfold On at h a
    rw [h,a]
    grind
  exact perp_cross (Expr.eval sqrt vals (1 / divisor f)) _ _ _ (both _ h₁ a1) (both _ h₂ a2)

theorem parallel (params : Brackets bounds vals) {f : Face} {i : Nat}
    (hi : fixes f i = true) :
    cross (vector sqrt vals f) (Expr.point sqrt vals (node i) - origin sqrt vals f) = ⟨0,0,0⟩ := by
  obtain ⟨h1,h2⟩ := _root_.of_decide_eq_true hi
  obtain ⟨a1,a2⟩ := _root_.of_decide_eq_true (anchor_ok f)
  exact perp_cross (Expr.eval sqrt vals (1 / divisor f)) _ _ _
    (perpendicular sqrt params h1 a1) (perpendicular sqrt params h2 a2)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem stationary (o w p : V K) (h : cross w (p-o) = ⟨0,0,0⟩) (z : K) :
    Arc.turn o w p z = p := by
  unfold Arc.turn
  dsimp only
  rw [Arc.first,h]
  cases p
  simp only [add_eq,scale,cross,V.mk.injEq]
  grind

def TrueTag (sqrt : Root K) (vals : Param → K) (p : Corner) : Prop :=
  ∀ i, p.tag = some i → Expr.point sqrt vals p.point = Expr.point sqrt vals (node i)

theorem turns (params : Brackets bounds vals) {p : Corner} (hp : TrueTag sqrt vals p)
    (f : Face) (z : Option X) : TrueTag sqrt vals (turn f z p) := by
  cases z with
  | none => exact hp
  | some z =>
    intro i hi
    obtain ⟨e,b⟩ := Option.filter_eq_some_iff.mp (show retain f p.tag = some i from hi)
    rw [turn_eq]
    unfold position
    rw [hp i e]
    exact stationary _ _ _ (parallel sqrt params b) _

theorem frame (params : Brackets bounds vals) (n : Nat) (f g : Face) {p : Corner}
    (hp : p ∈ side n f g) : TrueTag sqrt vals p := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  apply List.foldlRecOn (motive := TrueTag sqrt vals)
  · intro j e
    have : i = j := Option.some.inj e
    rw [this]
  · intro v hv z _
    exact turns sqrt params hv _ _

namespace Leaf

theorem endpoint (params : Brackets bounds vals) {l : Leaf} {p : Corner}
    (hp : p ∈ l.left) : TrueTag sqrt vals p := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  exact turns sqrt params (frame sqrt params _ _ _ hu) _ _

theorem retained (params : Brackets bounds vals) {l : Leaf} {p : Corner}
    (hp : p ∈ l.moving) : TrueTag sqrt vals p := by
  simp only [moving,List.mem_append] at hp
  rcases hp with (h|h)|h
  · exact endpoint sqrt params h
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    intro i hi
    obtain ⟨e,b⟩ := Option.filter_eq_some_iff.mp
      (show retain l.key.hinge u.tag = some i from hi)
    let p := Expr.point sqrt vals u.point
    let w := vector sqrt vals l.key.hinge
    let o := origin sqrt vals l.key.hinge
    let s := l.start.getD 0
    let t := l.finish
    let a := Ref.w l.key.hinge
    let d := Expr.eval sqrt vals ((t-s)/(1+s*t*dot a a))
    change p + scale d (cross w (p-o)) = _
    have he : p = Expr.point sqrt vals (node i) := endpoint sqrt params hu i e
    rw [he,parallel sqrt params b]
    have eq (x : V K) : x + scale d ⟨0,0,0⟩ = x := by
      cases x
      simp only [add_eq,scale,V.mk.injEq]
      grind
    exact eq _
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact turns sqrt params (frame sqrt params _ _ _ hu) _ _

end Leaf
end Ref.Sweep
end Bloom.Cert
