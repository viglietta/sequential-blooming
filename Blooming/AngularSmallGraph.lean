import Blooming.AngularSmallPlanes
import Blooming.Mesh

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}

def Support (r : Raw n) (j : Face n) (u : V) (b : ℝ) :=
  ∃ t : ℝ, 0 < t ∧ Target.real (r.normal j) = t • u ∧ (r.offset j:ℝ) = t*b

theorem Support.copies {j : Face n} {u : V} {b : ℝ} (e : Support r j u b) :
    Copies r j u := by
  obtain ⟨t,h,y,_⟩ := e
  exact ⟨t,h,y⟩

theorem Support.le {j : Face n} {u x : V} {b : ℝ} (e : Support r j u b) :
    dot (Target.real (r.normal j)) x ≤ (r.offset j:ℝ) ↔ dot u x ≤ b := by
  obtain ⟨t,h,y,w⟩ := e
  rw [y,w,dot_left,mul_le_mul_iff_right₀ h]

theorem Support.eq {j : Face n} {u x : V} {b : ℝ} (e : Support r j u b) :
    dot (Target.real (r.normal j)) x = (r.offset j:ℝ) ↔ dot u x = b := by
  obtain ⟨t,h,y,w⟩ := e
  rw [y,w,dot_left]
  exact ⟨mul_left_cancel₀ h.ne',congrArg (t*·)⟩

def constant (f : Mesh.Frame n) (j : Nat) :=
  Mesh.sumTo (fun i => f.β i * (f.slope i * f.start i)) j

structure Graph (a : Axes) (r : Raw n) (f : Mesh.Frame n) (δ κ : ℝ) : Prop where
  panel : ∀ k (h : k ≤ n), Support r (F k h) (normal a f k) (constant f k)
  guard : Support r Pattern.W (endNormal a f κ) (constant f n + κ*830)
  side : Support r (label .C) ((-1:ℝ) • a.D - δ • a.S) 0

variable {a : Axes} {δ : ℝ}

theorem Graph.strip (e : Graph a r f δ κ) : Matches a r f κ :=
  ⟨fun k h => (e.panel k h).copies,e.guard.copies⟩

theorem affine (a : Axes) (f : Mesh.Frame n) (k : Nat) (h : k ≤ n) (x : V) :
    dot x (normal a f k) - constant f k =
      dot x a.S - f.height k (dot x a.R) (dot x a.D) := by
  induction k with
  | zero => simp [normal,constant,Mesh.Frame.height,Mesh.sumTo]
  | succ j ih =>
    let i : Fin n := ⟨j,h⟩
    have g := ih (Nat.le_of_succ_le h)
    change dot x (normal a f (i.val+1)) - constant f (i.val+1) =
      dot x a.S - f.height (i.val+1) _ _
    have q : constant f (i.val+1) = constant f j + f.β i * (f.slope i*f.start i) :=
      Mesh.increment _ i
    rw [next,q,f.step i,f.line,dot_plus,jump,dot_right,dot_minus,dot_right]
    change dot x (normal a f i.val) - constant f j =
      dot x a.S - f.height i.val _ _ at g
    linarith only [g]

theorem Graph.feasible (e : Graph a r f δ κ) (s : r.Signs) {x : V} (h : s.body.contains x) :
    f.Feasible δ κ (dot x a.R) (dot x a.D) (dot x a.S) := by
  have u := (s.contained x).mp h
  constructor
  · have c := e.side.le.mp (u _)
    rw [dot_swap,dot_minus,dot_right,dot_right] at c
    linarith
  · intro k hk
    have c := (e.panel k hk).le.mp (u _)
    rw [dot_swap] at c
    linarith only [c,affine a f k hk x]
  · have c := e.guard.le.mp (u _)
    rw [dot_swap,endNormal,dot_plus,dot_right] at c
    unfold Mesh.Frame.guard
    linarith only [c,affine a f n le_rfl x]

theorem Graph.on {x : V} (e : Graph a r f δ κ) (s : r.Signs)
    (k : Nat) (h : k ≤ n) (m : s.body.onFace (number (F k h)) x) :
    dot x a.S = f.height k (dot x a.R) (dot x a.D) := by
  have u := m.2
  rw [s.plane_eq,s.offset_eq,Raw.plane_dot,Raw.level] at u
  have q := (e.panel k h).eq.mp (mul_left_cancel₀ (s.factor_pos _).ne' u)
  rw [dot_swap] at q
  linarith only [q,affine a f k h x]

theorem Graph.contact {x : V} (e : Graph a r f δ κ) (s : r.Signs)
    (u : f.Small δ κ) (i j : Nat) (v : i < j) (h : j ≤ n)
    (l : s.body.onFace (number (F i (v.le.trans h))) x)
    (m : s.body.onFace (number (F j h)) x) :
    j = i+1 ∧ ∃ k : Fin n, k.val = i ∧ f.left δ k ≤ dot x a.R ∧
      dot x a.R ≤ f.right κ k ∧ dot x a.D = f.D (dot x a.R) k ∧
      dot x a.S = f.ridge k (dot x a.R) :=
  u.complete (e.feasible s l.1) i j v h (e.on s i _ l) (e.on s j _ m)

theorem Graph.coords {x : V} (e : Graph a r f δ κ) (s : r.Signs)
    (u : f.Small δ κ) (j : Nat) (h : j ≤ n) (p : 0 < j)
    (m : s.body.onFace (number (F j h)) x) :
    (788 < dot x a.R ∧ dot x a.R < 832) ∧ (0 ≤ dot x a.D ∧ dot x a.D ≤ 8) ∧
      |dot x a.S| ≤ 9*f.mass := by
  have b := e.feasible s m.1
  have t := e.on s j h m
  obtain ⟨l,g⟩ := u.confine b j h p t
  have low : 0 ≤ dot x a.D := by
    have z : dot x a.S ≤ 0 := b.data 0 (Nat.zero_le n)
    linarith only [b.side,mul_nonpos_of_nonneg_of_nonpos u.side.le z]
  have hi : dot x a.D ≤ 8 := by
    let i : Fin n := ⟨j-1,by omega⟩
    have y := f.step (r:=dot x a.R) (d:=dot x a.D) i
    rw [show i.val + 1 = j by dsimp [i]; omega] at y
    by_contra! r
    have z := mul_pos (f.pos i) (sub_pos.mpr ((f.size l.le g.le i).2.trans r))
    linarith only [z,t,y,b.data i.val i.isLt.le]
  exact ⟨⟨l,g⟩,⟨low,hi⟩,t ▸ f.bound l.le g.le h (by linarith) hi⟩

end
end Bloom.Angular.Fan
