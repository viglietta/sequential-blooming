import Bloom.PatternDegrees

namespace Bloom.Pattern
variable {n : Nat}

def core (n : Nat) (i : Fin 30) : Triple n := (fixed n)[i.val]'i.isLt

theorem core_mem (n : Nat) (i : Fin 30) : core n i ∈ vertices n :=
  List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem i.isLt))

def attaches (u v : Face n) := match u with
  | none => false
  | some h => decide (parent h = v)

def free (u v : Face n) := decide (u ≠ v) && !attaches u v && !attaches v u
def hasPair (x : Triple n) (u v : Face n) := decide (u ∈ corners x ∧ v ∈ corners x)
def sharing (x y : Triple n) (u v : Face n) := free u v && hasPair x u v && hasPair y u v

def cutStep (x y : Triple n) :=
  x ∈ vertices n ∧ y ∈ vertices n ∧ ∃ u v, sharing x y u v = true

def Rooted (x : Triple n) := x ∈ vertices n ∧ Walk cutStep x (core n 4)

theorem grow {x y : Triple n} (h : x ∈ vertices n) (r : Rooted y)
    (u v : Face n) (e : sharing x y u v = true) : Rooted x :=
  ⟨h,.step ⟨h,r.1,u,v,e⟩ r.2⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1400000 in
theorem trunk (n : Nat) (i : Fin 30) (ne : i ≠ 26) : Rooted (core n i) := by
  have p4 : Rooted (core n 4) := ⟨core_mem ..,.stay _⟩
  have p0 : Rooted (core n 0) := grow (core_mem n 0) p4 (H) (label .a) (by rfl)
  have p22 : Rooted (core n 22) := grow (core_mem n 22) p4 (W) (label .a) (by cases n <;> rfl)
  have p28 : Rooted (core n 28) := grow (core_mem n 28) p4 (H) (W) (by cases n <;> rfl)
  have p1 : Rooted (core n 1) := grow (core_mem n 1) p0 (label .a) (label .B) (by rfl)
  have p6 : Rooted (core n 6) := grow (core_mem n 6) p22 (W) (label .T) (by cases n <;> rfl)
  have p23 : Rooted (core n 23) := grow (core_mem n 23) p22 (label .a) (label .T) (by rfl)
  have p14 : Rooted (core n 14) := grow (core_mem n 14) p28 (H) (label .Q) (by rfl)
  have p21 : Rooted (core n 21) := grow (core_mem n 21) p1 (label .a) (label .E) (by rfl)
  have p29 : Rooted (core n 29) := grow (core_mem n 29) p6 (label .C) (W) (by cases n <;> rfl)
  have p3 : Rooted (core n 3) := grow (core_mem n 3) p23 (label .a) (label .C) (by rfl)
  have p27 : Rooted (core n 27) := grow (core_mem n 27) p14 (label .Q) (label .Z) (by rfl)
  have p19 : Rooted (core n 19) := grow (core_mem n 19) p21 (label .E) (label .G) (by rfl)
  have p20 : Rooted (core n 20) := grow (core_mem n 20) p3 (label .C) (label .G) (by rfl)
  have p15 : Rooted (core n 15) := grow (core_mem n 15) p27 (I) (label .Z) (by rfl)
  have p18 : Rooted (core n 18) := grow (core_mem n 18) p19 (label .A) (label .E) (by rfl)
  have p17 : Rooted (core n 17) := grow (core_mem n 17) p20 (label .C) (label .A) (by rfl)
  have p16 : Rooted (core n 16) := grow (core_mem n 16) p15 (label .C) (label .Z) (by rfl)
  have p8 : Rooted (core n 8) := grow (core_mem n 8) p18 (label .A) (label .B) (by rfl)
  have p24 : Rooted (core n 24) := grow (core_mem n 24) p17 (label .R) (label .A) (by rfl)
  have p25 : Rooted (core n 25) := grow (core_mem n 25) p16 (label .R) (label .Z) (by rfl)
  have p7 : Rooted (core n 7) := grow (core_mem n 7) p8 (label .A) (label .b) (by rfl)
  have p2 : Rooted (core n 2) := grow (core_mem n 2) p24 (label .A) (label .P) (by rfl)
  have p5 : Rooted (core n 5) := grow (core_mem n 5) p25 (label .P) (label .Z) (by rfl)
  have p11 : Rooted (core n 11) := grow (core_mem n 11) p7 (H) (label .b) (by rfl)
  have p13 : Rooted (core n 13) := grow (core_mem n 13) p11 (label .b) (label .d) (by rfl)
  have p12 : Rooted (core n 12) := grow (core_mem n 12) p11 (H) (label .d) (by rfl)
  have p10 : Rooted (core n 10) := grow (core_mem n 10) p13 (label .b) (label .D) (by rfl)
  have p9 : Rooted (core n 9) := grow (core_mem n 9) p10 (label .B) (label .D) (by rfl)
  have rows : i = 4 ∨ i = 0 ∨ i = 22 ∨ i = 28 ∨ i = 1 ∨ i = 6 ∨ i = 23 ∨ i = 14 ∨ i = 21 ∨ i = 29 ∨ i = 3 ∨ i = 27 ∨ i = 19 ∨ i = 20 ∨ i = 15 ∨ i = 18 ∨ i = 17 ∨ i = 16 ∨ i = 8 ∨ i = 24 ∨ i = 25 ∨ i = 7 ∨ i = 2 ∨ i = 5 ∨ i = 11 ∨ i = 13 ∨ i = 12 ∨ i = 10 ∨ i = 9 := by omega
  rcases rows with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

@[simp] theorem free_C (j : Nat) (p : j ≤ n) : free (label .C) (F j p) = true := by
  cases j with
  | zero => rfl
  | succ i =>
    simp only [free,attaches,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not]
    have g : parent (.inr (⟨i,p⟩ : Fin n)) ≠ label .C := F_ne_C i (by omega : i ≤ n)
    exact ⟨⟨Ne.symm (F_ne_C _ _), by simp [F,panel,parent,parentFlag]⟩,decide_eq_false g⟩

theorem free_W (i : Fin n) :
    free W (F i.val (Nat.le_of_lt i.isLt)) = true := by
  have g : parent (n := n) (.inl .guard) ≠ F i.val (Nat.le_of_lt i.isLt) := by
    rw [parent,ite_eq_left rfl,Ne,F_eq]; omega
  obtain ⟨k,p⟩ := i
  cases k with
  | zero =>
    change (decide _ && !decide (parent (.inl .guard) = F 0 (Nat.zero_le n)) && _) = true
    simp only [decide_eq_false g]; rfl
  | succ i =>
    have q : parent (.inr (⟨i,by omega⟩ : Fin n)) ≠ W := F_ne_W i (by omega : i ≤ n)
    simp only [free,attaches,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨⟨Ne.symm (F_ne_W (i+1) (by omega : i+1 ≤ n)),g⟩,decide_eq_false q⟩

def cPoint : (i : Nat) → i ≤ n → Triple n
  | 0, _ => core n 26
  | i+1, p => rowC ⟨i,p⟩

def wPoint : (i : Nat) → i ≤ n → Triple n
  | 0, _ => core n 28
  | i+1, p => rowW ⟨i,p⟩

theorem cp_mem (i : Nat) (p : i ≤ n) : cPoint i p ∈ vertices n := by
  cases i with
  | zero => exact core_mem ..
  | succ i =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨⟨i,p⟩,List.mem_finRange _,rfl⟩))

theorem wp_mem (i : Nat) (p : i ≤ n) : wPoint i p ∈ vertices n := by
  cases i with
  | zero => exact core_mem ..
  | succ i =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨i,p⟩,List.mem_finRange _,rfl⟩)

theorem cp_has (i : Nat) (p : i ≤ n) : hasPair (cPoint i p) (label .C) (F i p) = true := by
  cases i with
  | zero => rfl
  | succ i =>
    change hasPair (rowC ⟨i,p⟩) (label .C) (panel ⟨i,p⟩) = true
    simp [hasPair,corners,rowC]

theorem wp_has (i : Nat) (p : i ≤ n) : hasPair (wPoint i p) W (F i p) = true := by
  cases i with
  | zero => rfl
  | succ i =>
    change hasPair (rowW ⟨i,p⟩) W (panel ⟨i,p⟩) = true
    simp [hasPair,corners,rowW]

theorem cp_root (i : Nat) (p : i ≤ n) : Rooted (cPoint i p) := by
  suffices ∀ m j (q : j ≤ n), n-j < m → Rooted (cPoint j q) from
    this _ i p (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro j q l
    by_cases e : j = n
    · subst j
      apply grow (cp_mem _ _) (trunk n 29 (by decide)) (label .C) (F n q)
      have w : core n 29 = (label .C,W,F n q) := rfl
      rw [sharing,cp_has,free_C,w]
      simp [hasPair,corners]
    · have r : j+1 ≤ n := by omega
      apply grow (cp_mem _ _) (ih (j+1) r (by omega)) (label .C) (F j q)
      rw [sharing,cp_has,free_C]
      change hasPair (rowC ⟨j,r⟩) (label .C) (F j q) = true
      simp [hasPair,corners,rowC]

theorem wp_root (i : Nat) (p : i ≤ n) : Rooted (wPoint i p) := by
  induction i with
  | zero => exact trunk n 28 (by decide)
  | succ i ih =>
    have q : i ≤ n := by omega
    apply grow (wp_mem _ _) (ih q) W (F i q)
    rw [sharing,wp_has,free_W ⟨i,p⟩]
    simp [hasPair,wPoint,corners,rowW]

theorem cut_connected {v : Triple n} (p : v ∈ vertices n) : Walk cutStep v (core n 4) := by
  simp only [vertices,List.mem_append,List.mem_map,List.mem_iff_get (l := fixed n)] at p
  rcases p with (⟨i,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · change Fin 30 at i
    change Walk cutStep (core n i) (core n 4)
    by_cases e : i = 26
    · subst i; exact (cp_root 0 (Nat.zero_le n)).2
    · exact (trunk n i e).2
  · exact (cp_root _ i.isLt).2
  · exact (wp_root _ i.isLt).2

end Bloom.Pattern
