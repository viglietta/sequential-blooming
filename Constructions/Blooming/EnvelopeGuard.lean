import Blooming.EnvelopeFan
import Blooming.Separation

namespace Bloom.Envelope
open Spatial
noncomputable section
variable {n : Nat}

inductive Tail (s : Slice n) (p : Spatial.V) (k : Nat) : Nat → List Bend → Prop
  | start : Tail s p k k []
  | extend {xs : List Bend} (i : Fin n) (b : Bend)
    (join : b.delta p = -s.jump p.2.1 i)
    (t : Tail s p k i.val xs) : Tail s p k (i.val+1) (b::xs)

variable {s : Slice n} {p q : Spatial.V} {k j : Nat} {xs : List Bend}

theorem Tail.total (t : Tail s p k j xs) :
    k ≤ j ∧ Guard.diff p xs = s.level p.2.1 j - s.level p.2.1 k := by
  induction t with
  | start => simp [Guard.diff]
  | extend i b join _ ih =>
    refine ⟨Nat.le_succ_of_le ih.1,?_⟩
    rw [Guard.diff,ih.2,join,s.step]
    ring

theorem Tail.neg (t : Tail s p k j xs) (a : s.Active p.2.1 k) :
    ∀ b ∈ xs, b.delta p ≤ 0 := by
  induction t with
  | start => simp
  | extend i b join t ih =>
    simp only [List.forall_mem_cons]
    rw [join]
    exact ⟨neg_nonpos.mpr (mul_nonneg (s.pos i).le
      (sub_nonneg.mpr (((s.exact_cell _ _).mp a).2.2 i t.total.1))),ih⟩

theorem separate {r : Slice n} {b : Bend} {κ μ : ℝ}
    (g : Guard.Opened b κ) (h : b.child.residual q = 0)
    (left : Tail s p k n xs) (right : Tail r q k n xs)
    (a : s.panel p.2.1 (-b.delta p) k) (w : r.guard q.2.1 (-b.delta q))
    (chain : Spatial.Fan.Patch p μ xs b.parent) (m : 0 ≤ μ) (ms : μ ≤ κ/4096)
    (var : Spatial.Fan.variation xs ≤ μ)
    (hx : (Spatial.Fan.run p xs).1 = (b.apply q).1)
    (hy : (Spatial.Fan.run p xs).2.1 = (b.apply q).2.1) :
    p = q ∧ b.delta p = 0 ∧ ∀ u ∈ xs, u.delta p = 0 := by
  have u := w n le_rfl
  have z := w k a.1.1
  unfold Slice.W at u z
  have t := (s.transition _ a.1 _).2.1.mp a
  refine Guard.separate g h (by linarith only [u]) chain m ms var (left.neg a.1)
    ?_ ?_ hx hy
  · rw [left.total.2]
    exact t
  · rw [right.total.2]
    linarith only [z]
end
end Bloom.Envelope
