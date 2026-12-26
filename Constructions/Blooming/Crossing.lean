import Blooming.Solid
import Blooming.Barrier

namespace Bloom.Spatial
open Filter Topology Set
noncomputable section
def mix (x y : V) (t : ℝ) := x + t • (y-x)

theorem mix_dot (w x y : V) (t : ℝ) :
    dot w (mix x y t) = (1-t)*dot w x+t*dot w y := by
  simp [mix,dot]; ring

theorem Hinge.mix_act (a : Hinge) (s : ℝ) (x y : V) (t : ℝ) :
    a.act s (mix x y t) = mix (a.act s x) (a.act s y) t := by
  have lin (z : V) : turn a.w s (t • z) = t • turn a.w s z := by
    rw [turn,cross_smul,cross_smul,turn]
    simp only [smul_add,smul_smul]
    rw [mul_comm t,mul_comm t]
  suffices e : a.act s (mix x y t) - a.act s x =
      mix (a.act s x) (a.act s y) t - a.act s x from sub_left_inj.mp e
  simp only [act,mix,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,
    add_sub_cancel_left,lin]

theorem Hinge.undo (a : Hinge) (s : ℝ) (x : V) : a.act s (a.act (-s) x) = x := by
  let z := x-a.origin
  have f := cayley a.w (-s) z
  have e : Equation a.w s (turn a.w (-s) z) z := by
    unfold Equation at *
    rw [← neg_sub,f,neg_smul,neg_neg,add_comm]
  rw [act,act,add_sub_cancel_left,unique (cayley ..) e]
  exact add_sub_cancel _ _

namespace Solid
variable {n : Nat} (d : Solid n) (s : Fin n → Time)

def world (f : Fin (n+1)) : V → V := d.action.place s (d.tree.path f)
theorem world_mix (f : Fin (n+1)) (x y : V) (t : ℝ) :
    d.world s f (mix x y t) = mix (d.world s f x) (d.world s f y) t := by
  unfold world
  induction d.tree.path f with
  | nil => rfl
  | cons i l ih =>
    change (d.hinge i).act (s i).val (d.action.place s l _) =
      mix ((d.hinge i).act _ (d.action.place s l x)) ((d.hinge i).act _ (d.action.place s l y)) t
    rw [ih,Hinge.mix_act]

theorem onto (f : Fin (n+1)) : Function.Surjective (d.world s f) := by
  unfold world
  induction d.tree.path f with
  | nil => intro p; exact ⟨p,rfl⟩
  | cons i l ih =>
    intro p
    obtain ⟨x,h⟩ := ih ((d.hinge i).act (-(s i).val) p)
    exact ⟨x,(congrArg ((d.hinge i).act (s i).val) h).trans (Hinge.undo ..)⟩

def relative (a b : Fin (n+1)) (x : V) :=
  (d.onto s b (d.world s a x)).choose

theorem common (a b : Fin (n+1)) (x : V) :
    d.world s b (d.relative s a b x) = d.world s a x :=
  (d.onto s b (d.world s a x)).choose_spec

theorem rel_mix (a b : Fin (n+1)) (x y : V) (t : ℝ) :
    d.relative s a b (mix x y t) = mix (d.relative s a b x) (d.relative s a b y) t := by
  apply (d.action.inject s (d.tree.path b) _ _).mp
  change d.world s b _ = d.world s b _
  rw [common,world_mix,world_mix,common,common]

def signed (a b : Fin (n+1)) (x : V) :=
  dot (d.plane b) (d.relative s a b x) - d.offset b

theorem sign_mix (a b : Fin (n+1)) (x y : V) (t : ℝ) :
    d.signed s a b (mix x y t) = (1-t)*d.signed s a b x + t*d.signed s a b y := by
  unfold signed;rw [rel_mix,mix_dot];ring

variable {d} {a b : Fin (n+1)} {x y : V} {t : ℝ}
theorem blend (p : d.onFace a x) (q : d.onFace a y) (l : 0 ≤ t) (h : t ≤ 1) :
    d.onFace a (mix x y t) := by
  constructor
  · intro i
    rw [mix_dot]
    linarith only [mul_le_mul_of_nonneg_left (p.1 i) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (q.1 i) l]
  · rw [mix_dot,p.2,q.2];ring

theorem enter (p : d.onFace a x) (q : d.inside a y) (l : 0 < t) (h : t ≤ 1) :
    d.inside a (mix x y t) := by
  refine ⟨blend p q.1 l.le h,fun i ne => ?_⟩
  rw [mix_dot]
  linarith only [mul_le_mul_of_nonneg_left (p.1 i) (sub_nonneg.mpr h),
    mul_lt_mul_of_pos_left (q.2 i ne) l]

variable {s}
theorem inside_plane (f : ∃ z, d.inside a z) (p : d.onFace a x) (q : d.onFace a y)
    (lo : d.signed s a b x < 0) (hi : 0 < d.signed s a b y) :
    ∃ z, d.inside a z ∧ d.signed s a b z = 0 := by
  obtain ⟨z,hz⟩ := f
  rcases lt_trichotomy (d.signed s a b z) 0 with l|e|r
  · let F := fun t => (1-t)*d.signed s a b y + t*d.signed s a b z
    have cont : Continuous F := by unfold F; fun_prop
    obtain ⟨t,ht,h⟩ := intermediate_value_Icc' (a:=0) (b:=1) zero_le_one cont.continuousOn
      (show (0:ℝ) ∈ Icc (F 1) (F 0) from
        ⟨by simpa [F] using l.le,by simpa [F] using hi.le⟩)
    have pos : 0 < t := ht.1.lt_of_ne (by rintro rfl;simp [F,hi.ne'] at h)
    exact ⟨_,enter q hz pos ht.2,by rw [sign_mix];exact h⟩
  · exact ⟨z,hz,e⟩
  · let F := fun t => (1-t)*d.signed s a b x + t*d.signed s a b z
    have cont : Continuous F := by unfold F; fun_prop
    obtain ⟨t,ht,h⟩ := intermediate_value_Icc (a:=0) (b:=1) zero_le_one cont.continuousOn
      (show (0:ℝ) ∈ Icc (F 0) (F 1) from
        ⟨by simpa [F] using lo.le,by simpa [F] using r.le⟩)
    have pos : 0 < t := ht.1.lt_of_ne (by rintro rfl;simp [F,lo.ne] at h)
    exact ⟨_,enter p hz pos ht.2,by rw [sign_mix];exact h⟩

theorem nearby {z : V} (h : d.inside b x) (e : dot (d.plane b) z = d.offset b) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ d.inside b (mix x z t) := by
  have good : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, i ≠ b → dot (d.plane i) (mix x z t) < d.offset i := by
    rw [eventually_all]
    intro i
    by_cases eq : i = b
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    have c : Continuous (fun t => (1-t)*dot (d.plane i) x+t*dot (d.plane i) z) := by fun_prop
    have k := c.continuousAt.eventually (gt_mem_nhds
      (show (1-(0:ℝ))*dot (d.plane i) x+0*dot (d.plane i) z < d.offset i by
        simpa using h.2 i eq))
    filter_upwards [k.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))] with t ht _
    rw [mix_dot]
    exact ht
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,st,ot⟩ := (good.and (small.and self_mem_nhdsWithin)).exists
  have v : dot (d.plane b) (mix x z t) = d.offset b := by rw [mix_dot,h.1.2,e];ring
  refine ⟨t,ot,st.le,⟨fun i => ?_,v⟩,ht⟩
  by_cases eq : i = b
  · exact eq.symm ▸ v.le
  · exact (ht i eq).le

theorem crossing {z : V} (ne : a ≠ b) (f : ∃ v, d.inside a v)
    (p : d.onFace a x) (q : d.onFace a y)
    (lo : d.signed s a b x < 0) (hi : 0 < d.signed s a b y)
    (r : d.onFace a z) (hit : d.inside b (d.relative s a b z)) :
    ¬ d.motion.Clear s := by
  obtain ⟨w,hw,e⟩ := inside_plane f p q lo hi
  obtain ⟨t,l,u,h⟩ := nearby hit (sub_eq_zero.mp e)
  rw [← rel_mix] at h
  have g := enter r hw l u
  intro clear
  exact clear ⟨a,_,g.1⟩ ⟨b,_,h.1⟩ ⟨ne,g,h⟩ (d.common s a b _).symm

end Solid
end
end Bloom.Spatial
