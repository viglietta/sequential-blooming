import Bloom.PatternUnique

namespace Bloom.Pattern
variable {n : Nat}

def CutEdge (x y : Triple n) := cutStep x y ∧ x ≠ y

theorem cut_symm {x y : Triple n} (e : CutEdge x y) : CutEdge y x := by
  obtain ⟨⟨a,b,u,v,h⟩,q⟩ := e
  refine ⟨⟨b,a,u,v,?_⟩,q.symm⟩
  simp [sharing] at h ⊢; grind

theorem real_walk {x : Triple n} (e : x ∈ vertices n) : Walk CutEdge x (core n 4) := by
  have w := cut_connected e
  generalize core n 4 = y at w ⊢
  induction w with
  | stay => exact .stay _
  | @step a b c h _ ih =>
    have r := ih h.2.1
    by_cases p : a = b
    · exact p ▸ r
    · exact .step ⟨h,p⟩ r

def pairTest (y : Triple n) (a b : Face n) := free a b && hasPair y a b
def meets (x y : Triple n) := pairTest y x.1 x.2.1 || pairTest y x.1 x.2.2 ||
  pairTest y x.2.1 x.2.2

private theorem swap {y : Triple n} {a b : Face n} (p : pairTest y a b = true) :
    pairTest y b a = true := by
  simp only [pairTest,free,hasPair,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨⟨p.1.1.1.symm,p.1.2⟩,p.1.1.2⟩,p.2.symm⟩

theorem meet {x y : Triple n} (e : CutEdge x y) : meets x y = true := by
  obtain ⟨⟨_,_,u,v,h⟩,_⟩ := e
  simp only [sharing,Bool.and_eq_true] at h
  have q : pairTest y u v = true := by rw [pairTest,h.1.1,h.2]; rfl
  have r := swap q
  have ne : u ≠ v := by
    have z := h.1.1
    simp only [free,Bool.and_eq_true,decide_eq_true_eq] at z
    exact z.1.1
  have z := h.1.2
  simp only [hasPair,decide_eq_true_eq,corners,List.mem_cons,List.not_mem_nil] at z
  simp only [meets,Bool.or_eq_true]
  grind

def dad (i : Fin 30) : Fin 30 :=
  [4,0,24,23,4,25,22,8,18,10,13,7,11,11,28,27,15,20,19,21,3,1,4,22,17,16,26,14,4,6][i.val]'i.isLt

def level (i : Fin 30) : Nat :=
  [1,4,22,10,0,23,5,21,18,28,27,24,26,25,7,14,17,16,15,12,13,8,2,6,19,20,29,11,3,9][i.val]'i.isLt

private def code : Face n → Nat
  | none => 0
  | some (.inl h) => (flagId h).val+1
  | some (.inr _) => 17

private def key (u v : Face n) := min (code u) (code v) * 20 + max (code u) (code v)
private def single (u v : Face n) := if free u v then [key u v] else []
private def keys (x : Triple n) := single x.1 x.2.1 ++ single x.1 x.2.2 ++ single x.2.1 x.2.2

private theorem memberKey {x : Triple n} {u v : Face n} (f : free u v = true)
    (h : hasPair x u v = true) : key u v ∈ keys x := by
  have g : free v u = true := by
    simp only [free,Bool.and_eq_true,decide_eq_true_eq] at *
    exact ⟨⟨f.1.1.symm,f.2⟩,f.1.2⟩
  have ne : u ≠ v := by
    simp only [free,Bool.and_eq_true,decide_eq_true_eq] at f
    exact f.1.1
  have r : key u v = key v u := by simp only [key,Nat.min_comm,Nat.max_comm]
  simp only [hasPair,decide_eq_true_eq,corners,List.mem_cons,List.not_mem_nil] at h
  have a : key u v ∈ single u v := by simp [single,f]
  have b : key u v ∈ single v u := by rw [r]; simp [single,g]
  rw [keys,List.mem_append,List.mem_append]
  grind

private def table : List (List Nat) :=
  [[2,43],
   [43,49],
   [25],
   [46,130],
   [2,16,56],
   [111],
   [136,256],
   [4,24],
   [23,24],
   [67],
   [67,87],
   [4,8,88],
   [8],
   [87,88],
   [15,235],
   [131,234],
   [131,233],
   [26,33],
   [23,29],
   [29,190],
   [26,130],
   [49,190],
   [56,256,52],
   [46,52],
   [25,33],
   [111,233],
   [135],
   [234,235],
   [16,15,316],
   [136,137]]

private def row (i : Fin 30) := table[i.val]'i.isLt

private def endpointsFor : Nat → Fin 30 × Fin 30
  | 2 => (0,4)
  | 4 => (7,11)
  | 8 => (11,12)
  | 15 => (14,28)
  | 16 => (4,28)
  | 23 => (8,18)
  | 24 => (7,8)
  | 25 => (2,24)
  | 26 => (17,20)
  | 29 => (18,19)
  | 33 => (17,24)
  | 43 => (0,1)
  | 46 => (3,23)
  | 49 => (1,21)
  | 52 => (22,23)
  | 56 => (4,22)
  | 67 => (9,10)
  | 87 => (10,13)
  | 88 => (11,13)
  | 111 => (5,25)
  | 130 => (3,20)
  | 131 => (15,16)
  | 135 => (26,26)
  | 136 => (6,29)
  | 137 => (29,29)
  | 190 => (19,21)
  | 233 => (16,25)
  | 234 => (15,27)
  | 235 => (14,27)
  | 256 => (6,22)
  | 316 => (28,28)
  | _ => (0,0)

private def checked (i : Fin 30) (z : Nat) : Bool :=
  let (a,b) := endpointsFor z
  decide ((i = a ∨ i = b) ∧
    (a = b ∨ (dad a = b ∧ level b < level a) ∨ (dad b = a ∧ level a < level b)))

set_option maxRecDepth 3000 in
private theorem checked_all :
    (List.finRange 30).all (fun i => (row i).all (checked i)) = true := by rfl

private theorem finalKeys (k : Nat) :
    keys (n:=k+1) (label .C,W,F (k+1) (Nat.le_refl _)) = [136,137] := by
  have no : free W (F (k+1) (Nat.le_refl _)) = false := by
    simp [free,attaches,parent]
  rw [keys]
  simp only [single,no,free_C]
  rfl

set_option maxRecDepth 3000 in
private theorem keys_eq (k : Nat) (i : Fin 30) : keys (core (k+1) i) = row i := by
  have eq : (fixed (k+1)).map keys = table := by
    simp only [fixed,List.map_cons,List.map_nil,finalKeys]
    rfl
  have hi : i.val < ((fixed (k+1)).map keys).length := by rw [eq]; exact i.isLt
  have g : keys (core (k+1) i) = ((fixed (k+1)).map keys)[i.val]'hi :=
    (List.getElem_map _).symm
  simp only [eq] at g
  exact g

theorem fixed_orientation (k : Nat) (i j : Fin 30) (e : CutEdge (core (k+1) i) (core (k+1) j)) :
    (dad i = j ∧ level j < level i) ∨ (dad j = i ∧ level i < level j) := by
  obtain ⟨⟨_,_,u,v,h⟩,neq⟩ := e
  simp only [sharing,Bool.and_eq_true] at h
  have ne : i ≠ j := fun p => neq (congrArg _ p)
  have test (a : Fin 30) (g : hasPair (core (k+1) a) u v = true) :
      checked a (key u v) = true := by
    apply List.all_eq_true.mp (List.all_eq_true.mp checked_all a (List.mem_finRange _))
    rw [←keys_eq k a]
    exact memberKey h.1.1 g
  have x := test i h.1.2
  have y := test j h.2
  simp only [checked,decide_eq_true_eq] at x y
  grind

end Bloom.Pattern
