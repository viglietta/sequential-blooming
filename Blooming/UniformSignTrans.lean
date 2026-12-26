import Blooming.UniformSignSlot

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits

open scoped Classical
noncomputable section

abbrev Reply := Option Port → Option Port × Digit
abbrev Chip := Kind Stamp

def recover (t : Tree Stamp) : Option Port × Digit :=
  match t with
  | .hole p r => (p,.inl r)
  | u => if h : u ∈ pool then (none,.inr ⟨u,h⟩) else (none,.inl .finish)

def inspect (e : Env Stamp) (k : Chip) (d : Digit) : Chip × Reply :=
  let t := unpack e k d
  (t.head,fun
    | none => (none,d)
    | some p => recover (Tree.down e.z t p))

theorem recover_ok (i : Nat) (t : Term) (u : stampable t) (v : Tree.clear t) :
    recover (t.map (stamp i)) = ((resolve t u v).1,slotDigit i (resolve t u v).2) := by
  have a := u i
  unfold resolve
  split
  · next h =>
    cases t <;> first | rfl | contradiction
  · next h =>
    cases t <;> first | contradiction | (simp only [Tree.map] at a; simp only [Tree.map,recover,dite_eq_left a,slotDigit])

def bitEnv (i : Nat) (k : Kind ℚ) (q : ℚ) := (ground q k).map (stamp i)
def chip (i : Nat) (x : Term) := x.head.map (stamp i)

def answer (i : Nat) (x : Term) (q : ℚ) (s : Slot) : Reply :=
  fun p => ((slide q x s p).1, slotDigit i (slide q x s p).2)

def Inherits (x : Term) (k : Kind ℚ) := ∀ a, markRoot x.head = some a → markRoot k = some a

theorem upstream {x : Term} {k : Kind ℚ} (h : Inherits x k) (q : ℚ) (s : Slot) :
    Inherits (draw q x s) k := fun _ e => h _ (root_source e)

theorem inspect_eq {x : Term} {k : Kind ℚ} (h : Inherits x k) (i : Nat) (q : ℚ) (s : Slot) :
    inspect (bitEnv i k q) (chip i x) (slotDigit i s) =
      (chip i (draw q x s),answer i x q s) := by
  have u : unpack (bitEnv i k q) (chip i x) (slotDigit i s) = (patch q x s).map (stamp i) := by
    rw [← unpack_eq q x s i]
    cases s with
    | pending => rfl
    | fresh r =>
      have e (v : ℚ) (m : x.head = .root v) : k = .root v := by
        have a := h v (by rw [m];rfl)
        cases k <;> first | contradiction | (simp [markRoot] at a;rw [a])
      unfold bitEnv chip
      generalize t : x.head = y
      cases y with
      | root a => rw [e _ t]
      | _ => cases r <;> rfl
  unfold inspect
  rw [u]
  apply Prod.ext
  · simp only [Tree.head_map,chip,draw,Tree.head_fill (patch_solid q x s)]
  · funext p
    cases p with
    | none => rfl
    | some p =>
      have a := recover_ok i _ (after_safe (patch_safe q x s) p) (patch_clear q x s p)
      rw [Tree.down_map] at a
      exact a

abbrev Stages := List (ℚ × Slot)

def stack : Stages → Term → Term
  | [],x => x
  | (q,s)::l,x => stack l (draw q x s)

def wind : Stages → Term → Option Port → Option Port × Stages
  | [],_,p => (p,[])
  | (q,s)::l,x,p =>
    let r := wind l (draw q x s) p
    let j := slide q x s r.1
    (j.1,(q,j.2)::r.2)

theorem wind_ok (l : Stages) (x : Term) (p : Option Port) :
    stack (wind l x p).2 (move x (wind l x p).1) = move (stack l x) p := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨q,s⟩
    simp only [wind,stack,slide_ok,ih]

theorem wind_params (l : Stages) (x : Term) (p : Option Port) :
    (wind l x p).2.map Prod.fst = l.map Prod.fst ∧ (wind l x p).2.length = l.length := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rcases a with ⟨q,s⟩
    simp only [wind,List.map_cons,List.length_cons,(ih _).1,(ih _).2,and_self]

theorem wind_none (l : Stages) (x : Term) : wind l x none = (none,l) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rcases a with ⟨q,s⟩; rw [wind,ih]; rfl

def load (l : List ℚ) : Stages :=
  (0,.fresh .begin)::(l.map fun q => (q,.fresh .test)) ++ [(0,.fresh .finish)]

theorem stack_lowered (l : List ℚ) (x : Term) :
    stack ((l.map fun q => (q,.fresh .test)) ++ [(0,.fresh .finish)]) x =
    rational (gateAt l x).code := by
  induction l generalizing x with
  | nil => rw [List.map_nil,List.nil_append,stack,stack,draw_fresh];rfl
  | cons q l ih => rw [List.map_cons,List.cons_append,stack,draw_fresh,ih];rfl

theorem stack_code (x : K) (l : List ℚ) : stack (load l) (embed x) =
    rational (x.compile l).num.sign.code := by
  rw [load,List.cons_append,stack,draw_fresh,stack_lowered,render,lowered]

end
end Bloom.Search.RealSpace.Radical.Uniform
