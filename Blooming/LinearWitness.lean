import Blooming.LinearLocal
import Blooming.CompactGraph

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

theorem diff_count {I : Type} (l : List I) (u v : I → Bool) :
    diff l u v = (SignedLocal.diffs u v l).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [diff_cons,ih,SignedLocal.diffs,SignedLocal.diffs,List.filter_cons]
    cases u i <;> cases v i <;> simp [Nat.add_comm]

theorem diff_one {x y : Word n} (e : Flip x y) :
    diff (List.finRange n) x y = 1 := by
  have le := (SignedLocal.hamming _ x y).mp
    ((SignedLocal.close_iff _ List.mem_finRange (List.nodup_finRange _) x y).mpr (.inr e))
  obtain ⟨i,ne,_⟩ := e
  have mem := SignedLocal.diff_mem.mpr ⟨List.mem_finRange i,ne⟩
  have pos := List.length_pos_of_mem mem
  rw [diff_count]
  omega

def agree (x y : Word n) (p : Pair n) :=
  if p.2 then !(x p.1 && y p.1) else x p.1 == y p.1

theorem three (x y : Word n) :
    diff (pairs n) (agree x x) (agree x y) +
    diff (pairs n) (agree x y) (agree y y) = 3*diff (List.finRange n) x y := by
  unfold pairs
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,diff_cons]
    have h (a b : Bool) :
        (if (!(a && a)) = (!(a && b)) then 0 else 1) +
        (if (a == a) = (a == b) then 0 else 1) +
        (if (!(a && b)) = (!(b && b)) then 0 else 1) +
        (if (a == b) = (b == b) then 0 else 1) = 3 * (if a = b then 0 else 1) := by
      cases a <;> cases b <;> rfl
    have := h (x i) (y i)
    simp only [agree,ite_true,Bool.false_eq_true,ite_false] at *
    omega

variable (G : Net m) (a b : Word m) (x y : Node m)

def topBit (x y : Word n) := decide (diff (List.finRange n) x y = 1)
def canonical := combine G a b x y (fun i => x i == y i) (fun i => !(x i && y i)) (topBit x y)

theorem exact (h : adjacent G a b x y) (z : Bool) :
    ell (test G a b) ⟨encode x,encode y,canonical G a b x y,z⟩ = (test G a b).T := by
  have eq (i) (_ : i ∈ List.finRange (m+2)) :
      SignedLocal.agreement (x i) (y i) (x i == y i) (!(x i && y i)) = 3 :=
    (SignedLocal.agreement_exact ..).mpr ⟨rfl,rfl⟩
  refine build G a b _ _ _ _ _ _ h.1 h.2.1 (fun i => eq i (List.mem_finRange _)) ?_
  have s := SignedLocal.high_sum _ x y _ _ eq
  rw [List.length_finRange,←diff_count] at s
  have le := (SignedLocal.hamming _ x y).mp ((close ..).mpr h.2.2)
  rw [←diff_count] at le
  by_cases e : diff (List.finRange (m+2)) x y = 1 <;>
    simp only [SignedLocal.high,topBit,e,decide_true,decide_false,Bool.toNat_true,
      Bool.toNat_false] <;> omega

def sideCost := diff (sideBits m G.length) (solution G a b x) (solution G a b y)
def auxCost (x y x' y' : Node m) :=
  diff (test G a b).as (canonical G a b x y) (canonical G a b x' y')

theorem cost_formula (x' y' : Node m) :
    auxCost G a b x y x' y' =
    sideCost G a b x x' + (sideCost G a b y y' +
      (diff (pairs (m+2)) (agree x y) (agree x' y') +
        (if topBit x y = topBit x' y' then 0 else 1))) := by
  change diff (more m G.length) _ _ = _
  rw [more]
  simp only [diff_append,diff_map,diff_cons]
  rfl

theorem both (f : Flip x y) :
    auxCost G a b x x x y + auxCost G a b x y y y = 2*sideCost G a b x y + 5 := by
  have h := three x y
  rw [diff_one f] at h
  rw [cost_formula,cost_formula]
  have xx : sideCost G a b x x = 0 := diff_self _
  have yy : sideCost G a b y y = 0 := diff_self _
  simp only [xx,yy,topBit,diff_self,diff_one f,decide_true,show decide (0=1) = false by decide,
    Bool.false_eq_true,Bool.true_eq_false,ite_false]
  omega

end Bloom.Compact.Linear
