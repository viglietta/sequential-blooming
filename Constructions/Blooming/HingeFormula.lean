module
public import Blooming.Compose
@[expose] public section
namespace Bloom.Spatial
noncomputable section

theorem cross_self (a : V) : cross a a = 0 := by ext <;> simp [cross] <;> ring
theorem anti (a b : V) : cross a b = -cross b a := by ext <;> simp [cross] <;> ring
theorem cross_twice (a b c : V) :
    cross a (cross b c) = dot a c • b - dot a b • c := by
  ext <;> simp [dot,cross] <;> ring

theorem restore_axis {a n : V} {t : ℝ} (u : sq n = 1) (orth : dot n a = 0)
    (ne : 1 + dot n (turn a t n) ≠ 0) : vector n (turn a t n) = t • a := by
  let p := turn a t n
  have c := congrArg (cross n) (cayley a t n)
  rw [cross_sub,cross_self,sub_zero,cross_smul,cross_twice,dot_plus,orth,zero_smul,
    sub_zero,show dot n n = 1 from u,add_comm (dot n _)] at c
  unfold vector
  rw [c,smul_comm t,← smul_assoc,smul_eq_mul,inv_mul_cancel₀ ne,one_smul]

theorem along_axis {a n m : V} (h : sq a = 1)
    (l : dot n a = 0) (r : dot m a = 0) (pos : 0 < dot a (vector n m)) :
    vector n m = mag (vector n m) • a := by
  have eq := decompose h (vector n m)
  have p := axis_of_faces l r
  rw [anti a,p,neg_zero,show cross 0 a = 0 by simp [cross],add_zero] at eq
  conv => rhs; rw [eq,mag_scale pos,mag_unit h,mul_one]
  exact eq

theorem turn_vec {a v : V} {m : V} {k : ℝ} (i : sq a = 1)
    (nz : 0 < sq (cross a v)) (h : turn a k (dir (cross a v)) = m) :
    turn a k v = dot a v • a + mag (cross a v) • cross m a := by
  have eq : turn a k (cross a v) = mag (cross a v) • m := by
    rw [← h,← turn_smul,reconstruct nz]
  have f : turn a k (cross (cross a v) a) = mag (cross a v) • cross m a := by
    rw [anti (cross a v),← neg_one_smul ℝ,turn_smul,axis_cross,eq,cross_smul,neg_one_smul,
      anti a m,smul_neg,neg_neg]
  conv => lhs; rw [decompose i v,turn_plus,f,turn_smul,axis a a (cross_self a)]

theorem full_tip {a v m : V} {k b : ℝ} (i : sq a = 1)
    (nz : 0 < sq (cross a v)) (h : turn a k (dir (cross a v)) = m)
    (den : 1+k*b ≠ 0) :
    turn a ((k-b)/(1+k*b)) v =
    dot a v • a + mag (cross a v) • turn a (-b) (cross m a) := by
  rw [compose i _ _ _ den,turn_vec i nz h,turn_plus,turn_smul,axis a a (cross_self a),turn_smul]

theorem original_turn (w x : V) :
    x + (2/(1+dot w w)) • cross w (x + cross w x) = turn w 1 x := by
  simp only [turn,denom,one_pow,one_mul,mul_one,sq,cross_add,smul_add,add_assoc]

theorem formula {a : V} (h : sq a = 1) (t : ℝ) (v : V) :
    v + (2*t/(1+t*t)) • cross a (v+t • cross a v) = turn a t v := by
  rw [turn,denom,h,mul_one,cross_add,cross_smul,smul_add,smul_smul,mul_comm (2*t/_),← add_assoc]
  rw [← pow_two,← mul_div_assoc,show t*(2*t)=2*t^2 by ring]

end
end Bloom.Spatial
end
