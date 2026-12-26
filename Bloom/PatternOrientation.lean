import Bloom.PatternStrips

namespace Bloom.Pattern
variable {k : Nat}

inductive Node (k : Nat) where
  | base (i : Fin 30)
  | row (s : Bool) (i : Fin (k+1))
  deriving DecidableEq

def atVertex : Node k → Triple (k+1)
  | .base i => core (k+1) i
  | .row s i => strip s i

theorem covers {v : Triple (k+1)} (h : v ∈ vertices (k+1)) :
    ∃ x, atVertex x = v := by
  simp only [vertices,List.mem_append,List.mem_map,List.mem_iff_get (l := fixed (k+1))] at h
  rcases h with (⟨i,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · exact ⟨.base i,rfl⟩
  · exact ⟨.row false i,rfl⟩
  · exact ⟨.row true i,rfl⟩

def height : Node k → Nat
  | .base i => if i = 26 then 31+k else level i
  | .row false i => 30 + (k-i.val)
  | .row true i => 30 + i.val

def inward : Node k → Node k
  | .base i => if i = 26 then .row false 0 else .base (dad i)
  | .row false i =>
      if h : i.val < k then .row false ⟨i.val+1,by omega⟩ else .base 29
  | .row true i =>
      if i.val = 0 then .base 28 else .row true ⟨i.val-1,by omega⟩

def Up (x y : Node k) := inward x = y ∧ height y < height x

private theorem bounds : ∀ i, level i < 30 := by decide

theorem height_bound (x : Node k) : height x ≤ 31+k := by
  cases x with
  | base i => have := bounds i; rw [height]; split <;> omega
  | row s i => cases s <;> rw [height] <;> omega

private theorem up_base {i j : Fin 30} (p : dad i = j ∧ level j < level i) :
    Up (k:=k) (.base i) (.base j) := by
  have a : i ≠ 26 := by
    rintro rfl
    have d : dad 26 = 26 := rfl
    have e := p.2
    rw [←p.1,d] at e
    omega
  have b : j ≠ 26 := by
    rintro rfl
    have l := bounds i
    have e := p.2
    change 29 < level i at e
    omega
  simp [Up,inward,height,a,b,p.1,p.2]

private theorem row_up {i j : Fin (k+1)} (e : i.val+1 = j.val) :
    Up (.row false i) (.row false j) ∧ Up (.row true j) (.row true i) := by
  have r : i.val < k := by omega
  have s : j.val ≠ 0 := by omega
  simp only [Up,inward,height,dite_eq_left r,ite_eq_right s,Node.row.injEq]
  exact ⟨⟨⟨trivial, Fin.ext e⟩,by omega⟩,
    ⟨⟨trivial,Fin.ext (by change j.val-1=i.val; omega)⟩,by omega⟩⟩

private theorem side_up {s : Bool} {i : Fin (k+1)} {j : Fin 30}
    (e : CutEdge (atVertex (.row s i)) (atVertex (.base j))) :
    Up (.row s i) (.base j) ∨ Up (.base j) (.row s i) := by
  rcases strip_fixed k s i j e with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,d⟩⟩ | ⟨rfl,rfl,rfl⟩
  · right
    exact ⟨rfl,by change 30+(k-0)<31+k; omega⟩
  · left
    refine ⟨?_,?_⟩
    · rw [inward,dite_eq_right (by omega)]
    · change 9 < 30 + (k - i.val)
      omega
  · exact .inl ⟨rfl,by change 3 < 30 + 0; decide⟩

theorem orientation {x y : Node k} (e : CutEdge (atVertex x) (atVertex y)) :
    Up x y ∨ Up y x := by
  rcases x with i | ⟨s,i⟩ <;> rcases y with j | ⟨t,j⟩
  · exact (fixed_orientation k i j e).imp up_base up_base
  · exact (side_up (cut_symm e)).symm
  · exact side_up e
  · obtain ⟨rfl,p⟩ := strip_pair (s:=s) (t:=t) (i:=i) (j:=j) e
    cases s
    · exact p.imp (fun h => (row_up h).1) (fun h => (row_up h).1)
    · exact p.symm.imp (fun h => (row_up h).2) (fun h => (row_up h).2)

def Forest {X : Type} (vs : List X) (e : X → X → Prop) :=
  ∀ P : X → Prop, (∃ x, x ∈ vs ∧ P x) →
    ∃ x, x ∈ vs ∧ P x ∧ ∀ y z, P y → P z → e x y → e x z → y = z

private theorem peak {P : Node k → Prop} (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → height y ≤ height x := by
  suffices ∀ m, (∀ x, P x → height x ≤ m) →
      ∃ x, P x ∧ ∀ y, P y → height y ≤ height x from
    this (31+k) (fun x _ => height_bound x)
  intro m
  induction m with
  | zero =>
    intro q
    obtain ⟨x,p⟩ := h
    exact ⟨x,p,fun y py => Nat.le_trans (q y py) (Nat.zero_le _)⟩
  | succ m ih =>
    intro q
    by_cases exactMax : ∃ x, P x ∧ height x = m+1
    · obtain ⟨x,px,f⟩ := exactMax
      exact ⟨x,px,fun y py => by rw [f]; exact q y py⟩
    · apply ih
      intro x p
      have h := q x p
      have l : height x ≠ m+1 := fun eq => exactMax ⟨x,p,eq⟩
      omega

theorem acyclic (n : Nat) (pos : 0 < n) : Forest (vertices n) CutEdge := by
  cases n with
  | zero => contradiction
  | succ k =>
    intro P start
    obtain ⟨v,hv,pv⟩ := start
    obtain ⟨w,rfl⟩ := covers hv
    obtain ⟨x,⟨hx,px⟩,top⟩ :=
      peak (P:=fun j => atVertex j ∈ vertices (k+1) ∧ P (atVertex j)) ⟨w,hv,pv⟩
    have only (y : Triple (k+1)) (p : P y) (e : CutEdge (atVertex x) y) :
        y = atVertex (inward x) := by
      obtain ⟨j,rfl⟩ := covers e.1.2.1
      have m := top j ⟨e.1.2.1,p⟩
      have u := (orientation e).resolve_right (fun z => Nat.not_lt_of_le m z.2)
      exact congrArg atVertex u.1.symm
    exact ⟨_,hx,px,fun y z py pz a b => (only y py a).trans (only z pz b).symm⟩

theorem cut_tree (n : Nat) (pos : 0 < n) :
    (vertices n).Nodup ∧ Forest (vertices n) CutEdge ∧
      (∀ {x y : Triple n}, CutEdge x y → CutEdge y x) ∧
      ∀ x, x ∈ vertices n → Walk CutEdge x (core n 4) :=
  ⟨vertices_nodup n pos,acyclic n pos,cut_symm,fun _ p => real_walk p⟩

end Bloom.Pattern
