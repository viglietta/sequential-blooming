import Bloom.Cert

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Touch
open Sweep V

def combine (a b c : K) (x y z : V K) := scale a x + scale b y + scale c z

def Affine (f : V K → K) := ∀ a b c x y z, a+b+c = 1 →
  f (combine a b c x y z) = a*f x + b*f y + c*f z

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem affine_dot (n : V K) (b : K) : Affine (fun x => dot n x - b) := by
  intro a c d x y z e
  dsimp only [combine]
  rw [Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem affine_gap (n p : V K) : Affine (fun x => dot n (x-p)) := by
  simp only [Leaf.linear]
  exact affine_dot n (dot n p)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem affine_neg {f : V K → K} (h : Affine f) : Affine (fun x => -f x) := by
  intro a b c x y z e
  dsimp only
  rw [h _ _ _ _ _ _ e]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem affine_turn {f : V K → K} (h : Affine f) (o w : V K) (s : K) :
    Affine (fun x => f (Arc.turn o w x s)) := by
  intro a b c x y z e
  rw [← h _ _ _ _ _ _ e]
  apply congrArg f
  unfold Arc.turn
  dsimp only
  generalize scale s w = u
  generalize 2 / (1+dot u u) = t
  simp only [combine,sub_eq,add_eq,scale,cross,V.mk.injEq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem cross_shift (u x : V K) (t : K) :
    cross u (x + scale t (cross u (x + cross u x))) =
      cross u x + scale t (cross u (cross u x) - scale (dot u u) (cross u x)) := by
  simp only [cross,scale,add_eq,sub_eq,dot,V.mk.injEq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem twice_shift (u x : V K) (t : K) :
    let A := cross u x
    let B := cross u A
    let k := dot u u
    cross u (A + scale t (B - scale k A)) = B - scale (t*k) (A + B) := by
  simp only [cross,scale,add_eq,sub_eq,dot,V.mk.injEq]
  grind

theorem inverse (o w p : V K) (s : K) :
    Arc.turn o (scale (-1) w) (Arc.turn o w p s) s = p := by
  let u := scale s w
  let t := 2/(1+dot u u)
  let d := p-o
  let q := p + scale t (cross u (d + cross u d))
  let A := cross u d
  let B := cross u A
  let k := dot u u
  have h : 0 < 1+k := by
    have nn : 0 ≤ k := Arc.k_nonneg u
    grind
  have ht : t*(1+k) = 2 := by
    unfold t
    rw [Field.div_eq_mul_inv]
    have e := Field.inv_mul_cancel (a:=1+k) (by grind)
    change (2:K)*(1+k)⁻¹*(1+k) = 2
    grind
  have axis : scale s (scale (-1) w) = scale (-1) u := by
    simp only [u,scale,V.mk.injEq]
    grind
  have neg (v : V K) : cross (scale (-1) u) v = scale (-1) (cross u v) := by
    simp only [cross,scale,V.mk.injEq]
    grind
  have norm : dot (scale (-1) u) (scale (-1) u) = dot u u := by
    simp only [dot,scale]
    grind
  have c : cross u (q-o) = A + scale t (B - scale k A) := by
    rw [← show cross u (d + scale t (cross u (d + cross u d))) = A + scale t (B - scale k A)
      from cross_shift u d t]
    have e (v : V K) : p+v-o = d+v := by simp only [d,add_eq,sub_eq,V.mk.injEq]; grind
    unfold q
    rw [e]
  have dist (x y : V K) : cross u (x + scale (-1) y) = cross u x - cross u y := by
    simp only [cross,scale,add_eq,sub_eq,V.mk.injEq]
    grind
  have dist' : cross u (d + cross u d) = A + B := by
    simp only [A,B,cross,add_eq,V.mk.injEq]
    grind
  change Arc.turn o (scale (-1) w) q s = p
  unfold Arc.turn
  dsimp only
  rw [axis,norm,neg,neg,dist,c]
  have eq2 : cross u (A + scale t (B - scale k A)) = B - scale (t*k) (A + B) :=
    twice_shift u d t
  rw [eq2]
  change q + scale t _ = p
  unfold q
  rw [dist']
  cases p
  simp only [scale,add_eq,sub_eq,V.mk.injEq]
  grind

end Ref.Touch
end Bloom.Cert
