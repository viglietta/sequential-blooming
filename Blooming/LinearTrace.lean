import Bloom.Logic

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

section
variable {X : Type} {R : X → X → Prop} {fee : X → X → Nat}
    {x y z : X} {d e i j : Nat}

inductive Trace (R : X → X → Prop) (fee : X → X → Nat) : X → X → Nat → Nat → Prop
  | stay (x : X) : Trace R fee x x 0 0
  | step {x y z : X} {d i : Nat} (edge : R x y) (tail : Trace R fee y z d i) :
      Trace R fee x z (1+d) (fee x y+i)

theorem Trace.single (h : R x y) : Trace R fee x y 1 (fee x y) := .step h (.stay _)
theorem Trace.trans (p : Trace R fee x y d i) (q : Trace R fee y z e j) :
    Trace R fee x z (d+e) (i+j) := by
  induction p with
  | stay => simpa using q
  | step u _ ih => rw [Nat.add_assoc,Nat.add_assoc]; exact .step u (ih q)

theorem Trace.counts (p : Trace R fee x y d i) :
    Count R (fun _ _ => 1) x y d ∧ Count R fee x y i := by
  induction p with
  | stay => exact ⟨.stay _,.stay _⟩
  | step u _ ih => exact ⟨.step u ih.1,.step u ih.2⟩

def Limited (R : X → X → Prop) (fee : X → X → Nat) (x y : X) (d i : Nat) :=
  ∃ r, Trace R fee x y r i ∧ r ≤ d

theorem Limited.raise (p : Limited R fee x y d i) (h : d ≤ e) : Limited R fee x y e i := by
  obtain ⟨_,w,v⟩ := p
  exact ⟨_,w,Nat.le_trans v h⟩

theorem Limited.trans (p : Limited R fee x y d i) (q : Limited R fee y z e j) :
    Limited R fee x z (d+e) (i+j) := by
  obtain ⟨_,v,c⟩ := p
  obtain ⟨_,w,f⟩ := q
  exact ⟨_,v.trans w,Nat.add_le_add c f⟩

theorem Limited.single (h : R x y) : Limited R fee x y 1 (fee x y) :=
  ⟨1,.single h,Nat.le_refl _⟩
theorem Limited.stay (x : X) : Limited R fee x x 0 0 := ⟨0,.stay _,Nat.le_refl _⟩
end

section
variable {I : Type} {u v w : I → Bool}

def diff (l : List I) (u v : I → Bool) := (l.map fun i => if u i = v i then 0 else 1).sum

@[simp] theorem diff_self (l : List I) : diff l u u = 0 := by
  induction l <;> simp_all [diff]

@[simp] theorem diff_cons (i : I) (l : List I) :
    diff (i::l) u v = (if u i = v i then 0 else 1) + diff l u v := by simp [diff]

@[simp] theorem diff_append (l r : List I) :
    diff (l++r) u v = diff l u v + diff r u v := by simp [diff]

theorem diff_map {J : Type} (l : List J) (f : J → I) :
    diff (l.map f) u v = diff l (fun i => u (f i)) (fun i => v (f i)) := by
  simp [diff,Function.comp_def]

theorem symm (l : List I) : diff l u v = diff l v u := by simp [diff,eq_comm]

theorem local_eq (l : List I) (h : ∀ i ∈ l, u i = v i) : diff l u w = diff l v w := by
  unfold diff
  exact congrArg List.sum (List.map_congr_left (fun i hi => by rw [h i hi]))

theorem diff_limit (l : List I) (u v : I → Bool) : diff l u v ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => rw [diff_cons,List.length_cons]; split <;> omega

def common (z : Bool) (u v : I → Bool) (i : I) := if u i = v i then u i else z

theorem diff_split (z : Bool) (l : List I) :
    diff l u (common z u v) + diff l v (common z u v) = diff l u v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [diff_cons,diff_cons,diff_cons]
    have eq : (if u i = common z u v i then 0 else 1) +
        (if v i = common z u v i then 0 else 1) = (if u i = v i then 0 else 1) := by
      unfold common
      cases u i <;> cases v i <;> cases z <;> rfl
    omega

end

end Bloom.Compact.Linear
