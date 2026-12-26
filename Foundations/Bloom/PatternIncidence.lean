import Bloom.PatternLeaves

namespace Bloom.Pattern
open Trace (Flag)
variable {n : Nat}

abbrev Triple (n : Nat) := Face n × Face n × Face n

def fixed (n : Nat) : List (Triple n) :=
  [(H,label .a,label .B),
   (label .a,label .B,label .E),
   (H,label .A,label .P),
   (label .a,label .C,label .G),
   (H,label .a,W),
   (H,label .P,label .Z),
   (label .C,W,label .T),
   (H,label .A,label .b),
   (label .A,label .B,label .b),
   (H,label .B,label .D),
   (label .B,label .b,label .D),
   (H,label .b,label .d),
   (H,label .D,label .d),
   (label .b,label .D,label .d),
   (H,label .Q,label .Z),
   (label .C,I,label .Z),
   (label .C,label .R,label .Z),
   (label .C,label .R,label .A),
   (label .A,label .B,label .E),
   (label .A,label .E,label .G),
   (label .A,label .C,label .G),
   (label .a,label .E,label .G),
   (W,label .a,label .T),
   (label .C,label .a,label .T),
   (label .P,label .R,label .A),
   (label .P,label .R,label .Z),
   (label .C,I,label .Q),
   (I,label .Q,label .Z),
   (H,W,label .Q),
   (label .C,W,F n (Nat.le_refl _))]

def rowC (i : Fin n) : Triple n := (label .C,F i.val (Nat.le_of_lt i.isLt),panel i)
def rowW (i : Fin n) : Triple n := (W,F i.val (Nat.le_of_lt i.isLt),panel i)

def vertices (n : Nat) := fixed n ++ (List.finRange n).map rowC ++ (List.finRange n).map rowW

theorem vertex_count (n : Nat) : (vertices n).length = 2*n+30 := by
  have r : (fixed n).length = 30 := rfl
  simp only [vertices,List.length_append,List.length_map,List.length_finRange,r]
  omega

def touches (u v w : Face n) : List (Hinge n) :=
  match u with
  | none => []
  | some h => if parent h = v ∨ parent h = w then [h] else []

def incident (v : Triple n) :=
  touches v.1 v.2.1 v.2.2 ++ touches v.2.1 v.2.2 v.1 ++ touches v.2.2 v.1 v.2.1

def corners (v : Triple n) := [v.1,v.2.1,v.2.2]
def cutDegree (v : Triple n) := 3 - (incident v).length

theorem no_self (h : Hinge n) : parent h ≠ some h := by
  intro p
  have r := route_step h
  rw [p] at r
  have l := congrArg List.length r
  simp at l

theorem incident_iff (v : Triple n) (h : Hinge n) :
    h ∈ incident v ↔ some h ∈ corners v ∧ parent h ∈ corners v := by
  have eq (x y z : Face n) : h ∈ touches x y z ↔
      some h = x ∧ (parent h = y ∨ parent h = z) := by
    cases x
    · simp [touches]
    · simp only [touches, Option.some.injEq]
      split <;> simp <;> grind
  simp only [incident,List.mem_append,eq,corners,List.mem_cons,List.not_mem_nil]
  have := no_self h
  grind

def fixedInc (n : Nat) : List (List (Hinge n)) :=
  [[.inl .B],
   [.inl .E],
   [.inl .A,.inl .P],
   [.inl .a],
   [],
   [.inl .P,.inl .Z],
   [.inl .T],
   [.inl .A],
   [.inl .b],
   [.inl .B,.inl .D],
   [.inl .b],
   [],
   [.inl .D,.inl .d],
   [.inl .d],
   [.inl .Z],
   [.inl .V],
   [.inl .C],
   [.inl .C],
   [.inl .E],
   [.inl .G],
   [.inl .G],
   [.inl .a],
   [],
   [.inl .T],
   [.inl .R],
   [.inl .R],
   [.inl .V,.inl .Q],
   [.inl .Q],
   [],
   [.inl .guard]]

theorem end_incident (k : Nat) :
    incident (n:=k+1) (label .C,W,F (k+1) (Nat.le_refl _)) = [.inl .guard] := by
  have p : touches (n:=k+1) W (F (k+1) (Nat.le_refl _)) (label .C) = [.inl .guard] := by
    simp [touches,parent]
  simp only [incident,p]
  cases k <;> rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem fixed_check (k : Nat) : (fixed (k+1)).map incident = fixedInc (k+1) := by
  simp only [fixed, List.map_cons,List.map_nil,end_incident]
  rfl

@[simp] theorem F_ne_C (m : Nat) (p : m ≤ n) : F m p ≠ label .C := by
  cases m <;> simp [F,panel,label]

@[simp] theorem F_ne_W (m : Nat) (p : m ≤ n) : F m p ≠ W := by
  cases m <;> simp [F,panel,label,W]

@[simp] theorem F_eq {i j : Nat} {p : i ≤ n} {q : j ≤ n} :
    F i p = F j q ↔ i = j := by
  cases i <;> cases j <;> simp [F,panel,label]

theorem left_none (i : Fin n) (g : Face n) (s : g = W ∨ g = label .C) :
    touches (F i.val (Nat.le_of_lt i.isLt)) (panel i) g = [] := by
  obtain ⟨k,p⟩ := i
  cases k with
  | zero => rcases s with rfl|rfl <;> rfl
  | succ k =>
    change touches (panel ⟨k,by omega⟩) (panel ⟨k+1,p⟩) g = []
    have r : F k (by omega : k ≤ n) ≠ panel ⟨k+1,p⟩ := by
      change F k (by omega : k ≤ n) ≠ F (k+2) (by omega)
      simp
    rcases s with rfl|rfl <;> simp only [touches,panel,parent,r,F_ne_C,F_ne_W] <;> simp

theorem right_yes (i : Fin n) (g : Face n) :
    touches (panel i) g (F i.val (Nat.le_of_lt i.isLt)) = [.inr i] := by
  simp [touches,parent]

theorem incident_C (i : Fin n) : incident (rowC i) = [.inr i] := by
  unfold incident rowC
  simp only [left_none i _ (.inr rfl),right_yes]
  obtain ⟨k,p⟩ := i
  cases k <;> rfl

theorem incident_W (i : Fin n) :
    incident (rowW i) = (if i.val+1=n then [.inl .guard] else []) ++ [.inr i] := by
  unfold incident rowW
  simp only [left_none i _ (.inl rfl),right_yes,List.append_nil]
  have u : F n (Nat.le_refl _) ≠ F i.val (Nat.le_of_lt i.isLt) := by rw [Ne,F_eq]; omega
  have v : F n (Nat.le_refl _) = panel i ↔ i.val+1 = n := by
    rw [← F_succ,F_eq,eq_comm]
  simp only [touches,parent,ite_true,u,v,false_or]

end Bloom.Pattern
