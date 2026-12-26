import Bloom.CertCollapsed

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep.Collapsed
open V

variable (sqrt : Root K) {vals : Param → K}

theorem same_points (n : Nat) (f g : Face) :
    (localSide n f g).map Corner.point = (side n f g).map Corner.point := by
  have aux (l : List Face) (x y : Corner) (e : x.point = y.point) :
      (l.foldl (fun v z =>
        let t := before n z
        shift z (if z ∈ path f then t else t.map Neg.neg) v) x).point =
      (l.foldl (fun v z =>
        let t := before n z
        turn z (if z ∈ path f then t else t.map Neg.neg) v) y).point := by
    induction l generalizing x y with
    | nil => exact e
    | cons k l ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      unfold shift
      dsimp only
      cases (if k ∈ path f then before n k else (before n k).map Neg.neg) <;>
        simp only [turn,e]
  rw [localSide,side,List.map_map,List.map_map]
  apply congrArg (fun m => (cycle f).map m)
  funext i
  exact aux _ _ _ rfl

theorem convert (n : Nat) (f g : Face) {p : Corner} (hp : p ∈ side n f g) :
    ∃ q ∈ localSide n f g, q.point = p.point := by
  apply List.mem_map.mp
  rw [same_points]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

theorem recover (n : Nat) (f g : Face) {p : Corner} (hp : p ∈ localSide n f g) :
    ∃ q ∈ side n f g, q.point = p.point := by
  apply List.mem_map.mp
  rw [← same_points]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

theorem alias_parallel (params : Brackets bounds vals) {f : Face} {i : Nat} (h : keeps f i) :
    cross (vector sqrt vals f) (Expr.point sqrt vals (node i) - origin sqrt vals f) = ⟨0,0,0⟩ := by
  simp only [keeps,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|⟨rfl,rfl|rfl⟩)|⟨rfl,rfl⟩
  · exact parallel sqrt params h
  · rw [← (collapse sqrt params).1]
    exact parallel sqrt params (by decide +kernel)
  · rw [← (collapse sqrt params).2]
    exact parallel sqrt params (by decide +kernel)
  · exact axis_of_incidence sqrt params (f:=.a) (planar sqrt params (by decide +kernel))
      (planar sqrt params (f:=.E) (by decide +kernel))

theorem shifted (params : Brackets bounds vals) {p : Corner} (hp : TrueTag sqrt vals p)
    (f : Face) (z : Option X) : TrueTag sqrt vals (shift f z p) := by
  cases z with
  | none => exact hp
  | some z =>
    intro i hi
    obtain ⟨e,b⟩ := Option.filter_eq_some_iff.mp
      (show p.tag.filter (keeps f) = some i from hi)
    change Expr.point sqrt vals (turn f (some z) p).point = _
    rw [turn_eq]
    unfold position
    rw [hp i e]
    exact stationary _ _ _ (alias_parallel sqrt params b) _

theorem local_tag (params : Brackets bounds vals) {n : Nat} {f g : Face} {p : Corner}
    (hp : p ∈ localSide n f g) : TrueTag sqrt vals p := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  apply List.foldlRecOn (motive := TrueTag sqrt vals)
  · intro j e
    have : label i = j := Option.some.inj e
    subst j
    unfold label
    split
    · subst i
      exact (collapse sqrt params).1
    · split
      · subst i
        exact (collapse sqrt params).2
      · rfl
  · intro v hv z _
    exact shifted sqrt params hv _ _

namespace Rule

theorem tag (params : Brackets bounds vals) {r : Rule} {p : Corner}
    (hp : p ∈ r.moving) : TrueTag sqrt vals p := by
  simp only [moving,List.mem_append,List.mem_map] at hp
  rcases hp with ((⟨v,h,rfl⟩|⟨v,h,rfl⟩)|⟨v,h,rfl⟩)
  · exact shifted sqrt params (local_tag sqrt params h) _ _
  · intro i h'
    obtain ⟨e,b⟩ := Option.filter_eq_some_iff.mp
      (show (r.left v).tag.filter (keeps r.key.hinge) = some i from h')
    let p := Expr.point sqrt vals (r.left v).point
    let w := vector sqrt vals r.key.hinge
    let o := origin sqrt vals r.key.hinge
    let s := r.leaf.start.getD 0
    let t := r.leaf.finish
    let a := Ref.w r.key.hinge
    let d := Expr.eval sqrt vals ((t-s)/(1+s*t*dot a a))
    change p + scale d (cross w (p-o)) = _
    have he : p = Expr.point sqrt vals (node i) :=
      shifted sqrt params (local_tag sqrt params h) _ _ _ e
    rw [he,alias_parallel sqrt params b]
    have eq (x : V K) : x + scale d ⟨0,0,0⟩ = x := by
      cases x
      simp only [add_eq,scale,V.mk.injEq]
      grind
    exact eq _
  · exact shifted sqrt params (local_tag sqrt params h) _ _

end Rule
end Ref.Sweep.Collapsed
end Bloom.Cert
