import Blooming.RealizeLegacy

namespace Bloom.Realize
noncomputable section
open Spatial Filter Topology

theorem mag_nn (x : V) : 0 ≤ mag x := Real.sqrt_nonneg _

theorem mag_zero : mag 0 = 0 := by simp [mag,Spatial.sq,dot]

theorem mag_add (x y : V) : mag (x+y) ≤ mag x + mag y := by
  have bound : dot x y ≤ mag x * mag y := by
    have h : (dot x y)^2 + Spatial.sq (cross x y) = Spatial.sq x * Spatial.sq y := by
      simp only [Spatial.sq,dot,cross];ring
    rw [←mag_sq x,←mag_sq y,←mul_pow] at h
    nlinarith only [h,nonneg (cross x y),mul_nonneg (mag_nn x) (mag_nn y)]
  have g : mag (x+y)^2 = mag x^2 + 2*dot x y + mag y^2 := by
    simp only [mag_sq,Spatial.sq,dot,Prod.fst_add,Prod.snd_add];ring
  nlinarith only [g,bound,mag_nn x,mag_nn y]

theorem mag_sub (x y : V) : mag (x-y) ≤ mag x + mag y := by
  have g : mag (-y) = mag y := by simp [mag,Spatial.sq,dot]
  simpa only [sub_eq_add_neg,g] using mag_add x (-y)

theorem mag_cross (x y : V) : mag (cross x y) ≤ mag x * mag y := by
  have h : (dot x y)^2 + mag (cross x y)^2 = (mag x * mag y)^2 := by
    rw [mul_pow,mag_sq,mag_sq,mag_sq]
    simp only [Spatial.sq,dot,cross];ring
  nlinarith only [h,sq_nonneg (dot x y),mul_nonneg (mag_nn x) (mag_nn y)]

theorem dist_le_mag (x y : V) : dist x y ≤ mag (x-y) := by
  have h := mag_sq (x-y)
  simp only [Spatial.sq,dot,Prod.fst_sub,Prod.snd_sub] at h
  change max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)) ≤ _
  simp only [max_le_iff,Real.dist_eq,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith only [h,mag_nn (x-y),sq_nonneg (x.1-y.1),
      sq_nonneg (x.2.1-y.2.1),sq_nonneg (x.2.2-y.2.2)]

theorem motion (w x : V) (t : Time) : mag (turn w t.val x-x) ≤ 2 * mag w * mag x := by
  have e := cayley w t.val x
  have p : mag (turn w t.val x) = mag x := by rw [mag,Spatial.norm e];rfl
  unfold Equation at e
  have sc (v : V) : mag (t.val • v) = t.val * mag v := by
    rcases t.property.1.eq_or_lt with a|a
    · rw [←a,zero_smul,zero_mul,mag_zero]
    · exact mag_scale a _
  rw [e,sc]
  calc
    _ ≤ mag (cross w (turn w t.val x+x)) := mul_le_of_le_one_left (mag_nn _) t.property.2
    _ ≤ mag w * (mag (turn w t.val x)+mag x) :=
      (mag_cross ..).trans (mul_le_mul_of_nonneg_left (mag_add ..) (mag_nn w))
    _ = _ := by rw [p];ring

variable {n : Nat}
def cost (h : Hinge) := 2 * mag h.w * (1+mag h.origin)

theorem hinge_motion (h : Hinge) (x : V) (t : Time) :
    mag (h.act t.val x-x) ≤ cost h * (1+mag x) := by
  have eq (p : V) : h.origin+p-x = p-(x-h.origin) := by ext <;> simp <;> ring
  rw [Hinge.act,eq]
  refine (motion ..).trans ?_
  unfold cost
  rw [mul_assoc (2*mag _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (mag_nn _))
  refine (mag_sub ..).trans ?_
  nlinarith only [mul_nonneg (mag_nn x) (mag_nn h.origin)]

def budget (d : Solid n) (l : List (Fin n)) := (l.map (fun j => cost (d.hinge j))).sum

theorem chain_motion (d : Solid n) (l : List (Fin n)) (s : Fin n → Time) (x : V) :
    mag (d.action.place s l x - x) ≤ budget d l * (1+mag x) := by
  induction l with
  | nil => simp [Action.place,budget,mag_zero]
  | cons j l ih =>
    let y := d.action.place s l x
    let f := (d.hinge j).act (s j).val
    change mag (f y - x) ≤ _
    have eq : mag (f y-f x) = mag (y-x) := by rw [mag,Hinge.distance];rfl
    have b := mag_add (f y-f x) (f x-x)
    rw [sub_add_sub_cancel,eq] at b
    have m : budget d (j::l) = cost (d.hinge j)+budget d l := by simp [budget]
    rw [m,add_mul,add_comm (_ * (1+mag x))]
    exact b.trans (add_le_add ih (hinge_motion _ _ _))

end
end Bloom.Realize
