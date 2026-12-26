import Blooming.LinearTransition

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

def gates (G : Net m) (x : Word m) (p : Pair G.length) :=
  fill (required (G.get p.1) - infl x (G.get p.1)) p.2

def pins (a b : Word m) (x : Node m) (p : Pair m) :=
  if p.2 then (!x (second m) && (raw x p.1 == b p.1))
  else (!x (first m) && (raw x p.1 == a p.1))

def free (x : Node m) := !x (first m) && !x (second m)

def gateChanges (G : Net m) (x y : Word m) :=
  diff (pairs G.length) (gates G x) (gates G y)

variable (G : Net m) (a b : Word m)
theorem side (x y : Node m) : sideCost G a b x y =
    gateChanges G (raw x) (raw y) + (diff (pairs m) (pins a b x) (pins a b y) +
      (if free x = free y then 0 else 1)) := by
  have eq (z : Node m) :
      (fun i : Pair m => solution G a b z (.inr (.inl i))) = pins a b z := by
    funext i
    rcases i with ⟨i,d⟩
    cases d <;> rfl
  rw [sideCost,sideBits]
  simp only [diff_append,diff_map,diff_cons,eq]
  rfl

def twin (l : List (Fin m)) := l.flatMap fun i => [(i,true),(i,false)]
theorem addPair (v w : Pair m → Bool) (i : Fin m) (l : List (Fin m)) :
    diff (twin (i::l)) v w =
      (if v (i,true) = w (i,true) then 0 else 1) +
      ((if v (i,false) = w (i,false) then 0 else 1) + diff (twin l) v w) := by
  simp [twin]

theorem initial_pins :
    diff (pairs m) (pins a b (start a)) (pins a b (plain a)) = m := by
  have h (l : List (Fin m)) :
      diff (twin l) (pins a b (start a)) (pins a b (plain a)) = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [addPair,ih,List.length_cons]
      simp [pins,start,plain,Nat.add_comm]
  exact (h (List.finRange m)).trans List.length_finRange

theorem final_pins :
    diff (pairs m) (pins a b (plain b)) (pins a b (stop b)) = m := by
  have h (l : List (Fin m)) :
      diff (twin l) (pins a b (plain b)) (pins a b (stop b)) = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [addPair,ih,List.length_cons]
      simp [pins,plain,stop,Nat.add_comm]
  exact (h (List.finRange m)).trans List.length_finRange

theorem plain_pins (x y : Word m) :
    diff (pairs m) (pins a b (plain x)) (pins a b (plain y)) = 2*diff (List.finRange m) x y := by
  have h (l : List (Fin m)) :
      diff (twin l) (pins a b (plain x)) (pins a b (plain y)) = 2*diff l x y := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [addPair,ih,diff_cons]
      have ef (p q r : Bool) : ((p == r) = (q == r)) ↔ p = q := by
        cases p <;> cases q <;> cases r <;> decide
      simp only [pins,plain,word_first,word_second,word_raw,Bool.not_false,Bool.true_and,
        Bool.false_eq_true,ite_false,ite_true,ef]
      omega
  exact h _

theorem initial_charge : charge G a b (start a) (plain a) = 2*m+12 := by
  rw [charge,side,initial_pins]
  simp [gateChanges,free,start,plain]
  omega

theorem final_charge : charge G a b (plain b) (stop b) = 2*m+12 := by
  rw [charge,side,final_pins]
  simp [gateChanges,free,stop,plain]
  omega

theorem plain_charge {x y : Word m} (h : Flip x y) :
    charge G a b (plain x) (plain y) = 14 + 2*gateChanges G x y := by
  rw [charge,side,plain_pins,diff_one h]
  simp [free,plain]
  omega

end Bloom.Compact.Linear
