module
public import Blooming.Guard
@[expose] public section
namespace Bloom.Spatial.Guard
open Fan
noncomputable section

theorem squeeze {k μ U T : ℝ} (k0 : 0 < k) (ks : k ≤ 1) (u : 0 ≤ U) (t : 0 ≤ T)
    (m : 0 ≤ μ) (ms : μ ≤ k/4096)
    (hi : T ≤ U+μ*(64*μ*T+2*k*U))
    (lo : U+k^2*U/8 ≤ T+k*(64*μ*T)) : T = 0 ∧ U = 0 := by
  have small := mul_le_mul_of_nonneg_right ms k0.le
  have small' := mul_self_le_mul_self m ms
  have x := mul_le_mul_of_nonneg_right small t
  have y := mul_le_mul_of_nonneg_right small u
  have z := mul_le_mul_of_nonneg_right small' t
  have a : 0 ≤ k^2*T := by positivity
  have b : 0 ≤ k^2*U := by positivity
  have p : T ≤ U + (k^2*T+k^2*U)/1024 := by linarith only [hi,y,z,a,b]
  have r : U+k^2*U/8 ≤ T+k^2*T/64 := by linarith only [lo,x]
  have e : k^2 ≤ 1 := by nlinarith
  have c : T ≤ 2*U := by
    linarith [mul_le_of_le_one_left t e, mul_le_of_le_one_left u e]
  have z' : k^2*U = 0 := by
    linarith only [b,p,r,mul_le_mul_of_nonneg_left c (sq_nonneg k)]
  have v := (mul_eq_zero.mp z').resolve_left (by positivity)
  exact ⟨by linarith,v⟩

def diff (p : V) : List Bend → ℝ
  | [] => 0
  | b :: s => -b.delta p + diff p s

theorem signed {p : V} {s : List Bend} (neg : ∀ b ∈ s, b.delta p ≤ 0) :
    H p s = diff p s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [H,diff,abs_of_nonpos (neg b (by simp)), ih (fun a i => neg a (List.mem_cons_of_mem _ i))]

theorem change {p q : V} {R : ℝ} (x : |p.1-q.1| ≤ R) (y : |p.2.1-q.2.1| ≤ R)
    (s : List Bend) : diff p s ≤ diff q s + Fan.variation s * R := by
  induction s with
  | nil => simp [diff,Fan.variation]
  | cons b s ih =>
    have t : size (p.1,p.2.1,q.2.2) q ≤ R := by
      exact max_le x (max_le y (by
        change |q.2.2-q.2.2| ≤ R
        rw [sub_self,abs_zero]
        exact (abs_nonneg _).trans x))
    have a : |b.delta p-b.delta q| ≤ b.variation * R := b.drift (x:=(p.1,p.2.1,q.2.2)) t
    rw [diff,diff,Fan.variation]
    linarith [(abs_le.mp a).1]

theorem off {p : V} {s : List Bend} (e : H p s = 0) :
    ∀ b ∈ s, b.delta p = 0 := by
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [H] at e
    have j := hpos p s
    have k := abs_nonneg (b.delta p)
    simp only [List.forall_mem_cons]
    exact ⟨abs_eq_zero.mp (by linarith),ih (by linarith)⟩

theorem separate {p q : V} {s : List Bend} {b : Bend} {k μ : ℝ}
    (g : Opened b k) (h : b.child.residual q = 0) (u : b.delta q ≤ 0)
    (chain : Patch p μ s b.parent) (m : 0 ≤ μ) (ms : μ ≤ k/4096)
    (total : Fan.variation s ≤ μ) (neg : ∀ a ∈ s, a.delta p ≤ 0)
    (sp : -b.delta p ≤ diff p s) (sq : diff q s ≤ -b.delta q)
    (hx : (run p s).1 = (b.apply q).1) (hy : (run p s).2.1 = (b.apply q).2.1) :
    p = q ∧ b.delta p = 0 ∧ ∀ a ∈ s, a.delta p = 0 := by
  let U := -b.delta q
  have u0 : 0 ≤ U := neg_nonneg.mpr u
  have k0 := g.pos
  obtain ⟨low,high,side⟩ := offset g h (U:=U) (neg_neg _).symm u0
  obtain ⟨x,y,_⟩ := uniform chain (by linarith [g.tiny]) m total
  rw [hx] at x
  rw [hy] at y
  have hp := hpos p s
  let R := 64*μ*H p s + 2*k*U
  have x' : |p.1-q.1| ≤ R := (abs_sub_le _ (b.apply q).1 _).trans
    (add_le_add (by rwa [abs_sub_comm]) high)
  have y' : |p.2.1-q.2.1| ≤ R := (abs_sub_le _ (b.apply q).2.1 _).trans
    (add_le_add (by rwa [abs_sub_comm]) side)
  have hi : H p s ≤ U+μ*R := by
    rw [signed neg]
    exact (change x' y' s).trans (add_le_add sq
      (mul_le_mul_of_nonneg_right total ((abs_nonneg _).trans x')))
  have line : -b.delta p = U + k*(p.1-q.1) := by
    simp only [U,Bend.delta,Sheet.atP,g.ax,g.ay]
    ring
  rw [← signed neg,line] at sp
  have lo : U + k^2*U/8 ≤ H p s + k*(64*μ*H p s) := by
    linarith only [sp,mul_le_mul_of_nonneg_left low k0.le,
      mul_le_mul_of_nonneg_left (abs_le.mp x).2 k0.le]
  obtain ⟨e,v⟩ := squeeze k0 (by linarith [g.tiny]) u0 hp m ms hi lo
  have r : R = 0 := by simp [R,e,v]
  have a := sub_eq_zero.mp (abs_nonpos_iff.mp (x'.trans r.le))
  have c := sub_eq_zero.mp (abs_nonpos_iff.mp (y'.trans r.le))
  have z := center chain
  rw [e] at z
  have zp := abs_nonpos_iff.mp z
  have zq : b.parent.residual q = 0 := by
    unfold U Bend.delta at v
    unfold Sheet.residual at h ⊢
    linarith
  have eq : p = q := by
    simp only [Sheet.residual,Sheet.atP,a,c] at zp zq
    exact Prod.ext a (Prod.ext c (by linarith))
  exact ⟨eq,eq.symm ▸ (neg_eq_zero.mp v),off e⟩

end
end Bloom.Spatial.Guard
end
