import Blooming.OpeningTwo
import Blooming.IntegerHull
import Blooming.RawSolidSwing
import Blooming.FaceBounds

namespace Bloom.Plan.IntegerHull
open Pattern Target Spatial
noncomputable section
variable {n : Nat}

theorem qq (a b : Quad) : Raw.qdot (normal a) (normal b) = (lhs a b : ℚ) := by
  simp [Raw.qdot,normal,lhs]

theorem limit {a p : Quad} (h : 0 < p.w) (l : lhs a p ≤ (a.w-1000000)*p.w) :
    Spatial.dot (real (normal a)) (real (point p)) ≤ (a.w:ℝ)-1000000 := by
  rw [← Raw.cast_dot,dot]
  have eq : (lhs a p:ℚ) / p.w ≤ (a.w:ℚ)-1000000 := by
    apply (div_le_iff₀ (by exact_mod_cast h)).mpr
    exact_mod_cast l
  exact_mod_cast eq

theorem radial {p : Quad} (h : 0 < p.w) (l : lhs p p ≤ 100000000*p.w*p.w) :
    Raw.qdot (point p) (point p) ≤ 100000000 := by
  have e : Raw.qdot (point p) (point p) = (lhs p p:ℚ) / ((p.w:ℚ)*p.w) := by
    simp only [Raw.qdot,point,lhs,Int.cast_add,Int.cast_mul]
    simp only [div_mul_div_comm,← add_div]
  rw [e]
  have pos : (0:ℚ) < p.w := by exact_mod_cast h
  apply (div_le_iff₀ (mul_pos pos pos)).mpr
  rw [← mul_assoc]
  exact_mod_cast l

theorem shift {a x y : V} (h : Spatial.sq a ≤ 250000000)
    (sm : Spatial.sq (y-x) ≤ 1600) :
    Spatial.dot a y - Spatial.dot a x < 1000000 := by
  have m := mul_le_mul h sm (nonneg _) (by norm_num)
  have s := swing_cross a (y-x)
  have u := nonneg (cross a (y-x))
  rw [← Solid.dot_diff]
  nlinarith only [u,s,m]

namespace Data
variable (d : Data n)

def hingeZ (n : Nat) : Fin (n+16) := idx (.inl .Z)
def hingeW (n : Nat) : Fin (n+16) := idx (.inl .guard)

def ready : Bool :=
  let z := d.plane (Pattern.label .Z)
  let a := d.plane (face (hingeW n).succ)
  let b := d.plane (face ((Pattern.tree n).parent (hingeW n)))
  decide (lhs z z ≤ 250000000) && decide (0 ≤ lhs a b) &&
    decide (1000000 * (lhs a a * lhs b b - (lhs a b)^2) ≤ lhs a a * lhs b b) &&
    (vertices n).all fun x =>
      let p := d.vertex x
      decide (lhs p p ≤ 100000000*p.w*p.w) &&
        (if W ∈ corners x then decide (lhs z p ≤ (z.w-1000000)*p.w) else true)

variable {d}
theorem pos (ok : d.check = true) {x} (h : x ∈ vertices n) : 0 < (d.vertex x).w := by
  simp only [check,row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact (ok.2 _ h).1

theorem seven_start (s : d.raw.Signs) {j : Pattern.Hinge n} (h : some j ∈ leaves n) :
    s.body.Terminal (idx j) := by
  apply Solid.terminal_of_leaf
  exact (s.shape.seven_leaves.2.2 (some j)).mpr h

theorem seven_strict (s : d.raw.Signs) {j : Pattern.Hinge n} (h : some j ∈ leaves n) :
    s.body.motion.Strict (folded _) (idx j) := Solid.first_turn (seven_start s h)

theorem z_strict (s : d.raw.Signs) :
    s.body.motion.Strict (folded _) (hingeZ n) :=
  seven_strict s (j:=.inl .Z) (by simp [leaves])

theorem w_strict (ok : d.check = true) (openable : d.ready = true) :
    let s := d.signs ok
    s.body.motion.Strict (toggle (folded _) (hingeZ n)) (hingeW n) := by
  intro s
  apply Solid.second_turn (seven_start s (j:=.inl .Z) (by simp [leaves]))
    (seven_start s (j:=.inl .guard) (by simp [leaves,W]))
    (by intro e; cases idx_eq.mp e)
  intro p hp t
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at openable
  obtain ⟨⟨⟨z,a⟩,b⟩,rows⟩ := openable
  have move : Spatial.sq ((s.body.hinge (hingeW n)).act t.val p - p) ≤ 1600 := by
    apply s.swing_contained _ _ _ _ _ _ hp.1
    · change (0:ℚ) ≤ Raw.qdot (normal _) (normal _)
      rw [qq];exact_mod_cast a
    · simp only [Raw.childForm,Raw.parentForm,raw,Function.comp_apply,qq]
      exact_mod_cast b
    intro x hx
    exact radial (pos ok hx) (rows x hx).1
  let l := (Pattern.label .Z : Face n)
  let v := real (d.raw.normal l)
  have vl : Spatial.sq v ≤ 250000000 := by
    change Spatial.dot (real (normal (d.plane l))) (real (normal (d.plane l))) ≤ _
    rw [← Raw.cast_dot,qq]
    exact_mod_cast z
  have original : Spatial.dot v p ≤ (d.raw.offset l:ℝ)-1000000 := by
    refine s.on_face W ?_ hp
    intro x hx here
    have o := (rows x hx).2
    rw [ite_eq_left here] at o
    exact limit (a:=d.plane l) (pos ok hx) (of_decide_eq_true o)
  change Spatial.dot (s.body.plane (number l)) _ < s.body.offset (number l)
  rw [s.plane_eq,s.offset_eq,Raw.plane_dot,Raw.level]
  have high : Spatial.dot v ((s.body.hinge (hingeW n)).act t.val p) < (d.raw.offset l:ℝ) := by
    linarith only [original,shift vl move]
  exact mul_lt_mul_of_pos_left high (s.factor_pos _)

end Data
end
end Bloom.Plan.IntegerHull
