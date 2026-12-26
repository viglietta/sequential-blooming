import Blooming.PlanShape

namespace Bloom.Pattern
variable {n : Nat}

theorem corner_kept (pos : 0 < n) (h : Hinge n) :
    ∃ x ∈ vertices n, some h ∈ corners x ∧ parent h ∈ corners x := by
  cases n with
  | zero => omega
  | succ k =>
    rcases h with s|i
    · have p : (fixedInc (k+1)).any (fun row => decide (Sum.inl s ∈ row)) = true := by
        cases s <;> rfl
      rw [← fixed_check] at p
      obtain ⟨row,r,q⟩ := List.any_eq_true.mp p
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp r
      exact ⟨x,List.mem_append_left _ (List.mem_append_left _ hx),
        (incident_iff x _).mp (of_decide_eq_true q)⟩
    · refine ⟨rowC i,cp_mem (i.val+1) i.isLt,(incident_iff _ _).mp ?_⟩
      simp [incident_C]

private def agrees (x : Triple n) (f : Face n) (y : Triple n) :=
  decide (f ∉ corners y) && (corners x).all fun g =>
    decide (g = f) || decide (g ∈ corners y)

private def acrossStrip (x : Triple n) (f : Face n) :=
  (x == core n 26 && f == I) || (x == core n 28 && f == H) ||
    (x == core n 29 && (f == W || f == label .C))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem fixed_table :
    (fixed 1).all (fun x => (corners x).all fun f =>
      acrossStrip x f || (fixed 1).any (agrees x f)) = true := by
  rfl

private def Across (x : Triple n) (f : Face n) :=
  ∃ y ∈ vertices n, f ∉ corners y ∧ ∀ g ∈ corners x, g ≠ f → g ∈ corners y

private theorem strip_mem (s : Bool) (i : Fin n) : strip s i ∈ vertices n := by
  cases s
  · exact cp_mem (i.val+1) i.isLt
  · exact wp_mem (i.val+1) i.isLt

private theorem strip_step (s : Bool) (i : Fin n) {f : Face n} (hf : f ∈ corners (strip s i)) :
    Across (strip s i) f := by
  have shape (t : Bool) (j : Fin n) :
      corners (strip t j) = [side t,F j.val (Nat.le_of_lt j.isLt),F (j.val+1) j.isLt] := rfl
  simp only [shape,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · refine ⟨strip (!s) i,strip_mem _ _,?_⟩
    simp only [shape,List.mem_cons,List.not_mem_nil,or_false,side_eq,side_ne]
    cases s <;> grind
  · by_cases last : i.val + 1 = n
    · refine ⟨core n 29,core_mem ..,?_⟩
      have endCorners : corners (core n 29) = [label .C,W,F n (Nat.le_refl _)] := rfl
      have eq : F (i.val+1) i.isLt = F n (Nat.le_refl _) := F_eq.mpr last
      simp only [shape,endCorners,List.mem_cons,List.not_mem_nil,or_false,eq,F_ne_C,F_ne_W,F_eq]
      cases s <;> simp only [side,ite_true,Bool.false_eq_true,ite_false] <;> grind
    · let j : Fin n := ⟨i.val+1,by omega⟩
      refine ⟨strip s j,strip_mem _ _,?_⟩
      have eq : F (i.val+1) i.isLt = F j.val (Nat.le_of_lt j.isLt) := rfl
      have ne : F i.val (Nat.le_of_lt i.isLt) ≠ side s := (side_ne _ _ _).symm
      simp only [shape,List.mem_cons,List.not_mem_nil,or_false,eq,F_eq,ne,j]
      grind
  · cases i with
    | mk i p =>
      cases i with
      | zero =>
        cases s
        · refine ⟨core n 26,core_mem ..,?_⟩
          change panel ⟨0,p⟩ ∉ [label .C,I,label .Q] ∧ ∀ g ∈ [label .C,label .Q,panel ⟨0,p⟩],
            g ≠ panel ⟨0,p⟩ → g ∈ [label .C,I,label .Q]
          simp [I,panel,label]
        · refine ⟨core n 28,core_mem ..,?_⟩
          change panel ⟨0,p⟩ ∉ [H,W,label .Q] ∧ ∀ g ∈ [W,label .Q,panel ⟨0,p⟩],
            g ≠ panel ⟨0,p⟩ → g ∈ [H,W,label .Q]
          simp [H,W,panel,label]
      | succ j =>
        let a : Fin n := ⟨j,by omega⟩
        refine ⟨strip s a,strip_mem _ _,?_⟩
        have ne : F (j+1+1) p ≠ side s := (side_ne _ _ _).symm
        simp only [shape,List.mem_cons,List.not_mem_nil,or_false,F_eq,ne,a]
        grind

private def widen (k : Nat) : Face 1 → Face (k+1)
  | none => none
  | some (.inl h) => label h
  | some (.inr _) => panel (Fin.last k)

private theorem widen_inj (k : Nat) : Function.Injective (widen k) := by
  rintro (_|(_|i)) (_|(_|j)) <;> simp [widen,panel,label]
  exact Subsingleton.elim _ _

private def liftTriple (k : Nat) (x : Triple 1) : Triple (k+1) :=
  (widen k x.1,widen k x.2.1,widen k x.2.2)

private theorem liftFixed (k : Nat) : (fixed 1).map (liftTriple k) = fixed (k+1) := rfl

private theorem liftCorners (k : Nat) (x : Triple 1) :
    corners (liftTriple k x) = (corners x).map (widen k) := rfl

private theorem fixed_step {k : Nat} {x : Triple (k+1)} {f : Face (k+1)}
    (hx : x ∈ fixed (k+1)) (hf : f ∈ corners x) : Across x f := by
  rw [← liftFixed] at hx
  obtain ⟨x,hx0,rfl⟩ := List.mem_map.mp hx
  rw [liftCorners] at hf
  obtain ⟨f,hf0,rfl⟩ := List.mem_map.mp hf
  have h := List.all_eq_true.mp (List.all_eq_true.mp fixed_table x hx0) f hf0
  rcases Bool.or_eq_true_iff.mp h with exceptional | common
  · simp only [acrossStrip,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at exceptional
    rcases exceptional with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl|rfl⟩
    · refine ⟨rowC 0,strip_mem false _,?_⟩
      change (I : Face (k+1)) ∉ [label .C,label .Q,panel 0] ∧
        ∀ g ∈ [label .C,I,label .Q], g ≠ I → g ∈ [label .C,label .Q,panel (0 : Fin (k+1))]
      simp [I,panel,label]
    · refine ⟨rowW 0,strip_mem true _,?_⟩
      change (H : Face (k+1)) ∉ [W,label .Q,panel 0] ∧
        ∀ g ∈ [H,W,label .Q], g ≠ H → g ∈ [W,label .Q,panel (0 : Fin (k+1))]
      simp [H,W,panel,label]
    · refine ⟨rowC (Fin.last k),strip_mem false _,?_⟩
      change W ∉ corners (rowC (Fin.last k)) ∧ ∀ g ∈ [label .C,W,panel (Fin.last k)],
        g ≠ W → g ∈ corners (rowC (Fin.last k))
      simp only [corners,rowC,List.mem_cons,List.not_mem_nil,or_false]
      have h := F_ne_W k (by omega : k ≤ k+1)
      simp only [W,label,panel,Fin.val_last] at *
      grind
    · refine ⟨rowW (Fin.last k),strip_mem true _,?_⟩
      change label .C ∉ corners (rowW (Fin.last k)) ∧ ∀ g ∈ [label .C,W,panel (Fin.last k)],
        g ≠ label .C → g ∈ corners (rowW (Fin.last k))
      simp only [corners,rowW,List.mem_cons,List.not_mem_nil,or_false]
      have h := F_ne_C k (by omega : k ≤ k+1)
      simp only [W,label,panel,Fin.val_last] at *
      grind
  · obtain ⟨y,hy,p⟩ := List.any_eq_true.mp common
    have q : liftTriple k y ∈ fixed (k+1) := by
      rw [← liftFixed]
      exact List.mem_map_of_mem hy
    refine ⟨_,List.mem_append_left _ (List.mem_append_left _ q),?_⟩
    simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at p
    rw [liftCorners,liftCorners]
    constructor
    · intro he
      obtain ⟨u,hu,d⟩ := List.mem_map.mp he
      exact p.1 (widen_inj k d ▸ hu)
    · intro g hg hne
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
      exact List.mem_map_of_mem ((p.2 u hu).resolve_left (fun e => hne (congrArg _ e)))

theorem corner_next (pos : 0 < n) {x : Triple n} (hx : x ∈ vertices n) {f : Face n}
    (hf : f ∈ corners x) :
    ∃ y ∈ vertices n, f ∉ corners y ∧ ∀ g ∈ corners x, g ≠ f → g ∈ corners y := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [vertices,List.mem_append,List.mem_map] at hx
    rcases hx with (h | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩
    · exact fixed_step h hf
    · exact strip_step false i hf
    · exact strip_step true i hf

end Bloom.Pattern
