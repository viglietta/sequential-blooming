import Blooming.CarriedRows

namespace Bloom.Plan.IntegerHull
open Pattern Target Spatial Branch
variable {n : Nat}

namespace Data
variable {d : Data n} {q w : Fin (n+16)}

theorem axisU (ok : d.check = true) (test : d.firstCheck q = true) :
    ∃ k : ℝ, ((d.signs ok).body.hinge q).w = k • v (d.baseU q) := by
  obtain ⟨k,_,_,eq⟩ := axis (normalA ok) (normalB ok) (baseAcute test)
  refine ⟨k,?_⟩
  rw [baseU,v,cp_cast]
  exact eq

theorem carry_out (ok : d.check = true) (test : d.firstCheck q = true) (h : d.carry q w = true)
    {j} (m : q ∈ (Pattern.tree n).path j) (e : j ≠ q.succ)
    {x} (hx : (d.signs ok).body.onFace j x) (t : Time) (lo : 0 < t.val) :
    let s := (d.signs ok).body
    s.offset j < Spatial.dot (s.plane j) ((s.hinge q).act t.val (s.before w j x)) := by
  let s := (d.signs ok).body
  let y := s.before w j x
  have orig : s.offset j ≤ Spatial.dot (s.plane j) y := by
    unfold y Solid.before
    split
    next eq => subst j; exact Solid.lift_out hx
    exact hx.2.ge
  have prod (a b : Quad) : Spatial.dot (real (normal a)) (real (normal b)) = (lhs a b:ℝ) :=
    inner a b
  have ⟨l,r⟩ := carried ok test h m e hx
  simp only [v,baseK,baseL,baseU,mix_cast,cp_cast,Int.cast_mul,Int.cast_ofNat,← prod] at l r
  have gain := progress (n:=v (d.plane (face j))) (normalA ok) (normalB ok)
    (baseAcute test) l r lo t.property.2
  apply orig.trans_lt
  change Spatial.dot (d.raw.plane (face j)) y < Spatial.dot (d.raw.plane (face j))
    (atQ (d.pivot q) + turn (vector (dir (v (d.baseA q))) (dir (v (d.baseB q))))
      t.val (y-atQ (d.pivot q)))
  rw [Raw.plane_dot,Raw.plane_dot,Corner.plus]
  apply mul_lt_mul_of_pos_left _ ((d.signs ok).factor_pos _)
  rw [Solid.dot_diff] at gain
  exact sub_lt_iff_lt_add'.mp gain

def hingeQ (n : Nat) : Fin (n+16) := idx (.inl .Q)

theorem third (ok : d.check = true) (test : d.firstCheck (hingeQ n) = true)
    (car : d.carry (hingeQ n) (hingeW n) = true)
    {p : Quad} (pp : 0 < p.w) (b : d.band (hingeQ n) (hingeW n) p = true)
    (z : d.liftedRow (hingeZ n) false (neg (d.baseU (hingeQ n))) p 1 = true) :
    (d.signs ok).body.motion.Strict (Solid.two (hingeZ n) (hingeW n)) (hingeQ n) := by
  obtain ⟨k,eq⟩ := axisU ok test
  apply Solid.two_branch (seven_start (d.signs ok) (j:=.inl .Z) (by simp [leaves]))
    (seven_start (d.signs ok) (j:=.inl .guard) (by simp [leaves,W]))
    (by intro h; cases idx_eq.mp h) (by intro h; cases idx_eq.mp h)
    (by intro h; cases idx_eq.mp h) _ _ eq (p:=atQ p)
  · exact fun _ hx => row_separation ok pp z hx
  · exact fun _ a _ hx => band_pass ok pp b a hx
  · exact fun _ a e _ hx => carry_out ok test car a e hx
  · change hingeQ n ∉ (Pattern.tree n).path (number (Pattern.label .Z))
    simp [tree_path,route,Pattern.label,fixedRoute,hingeQ]
  · change hingeQ n ∈ (Pattern.tree n).path (number W)
    simp [tree_path,route,W,spine,fixedRoute,hingeQ]

end Data
end Bloom.Plan.IntegerHull
