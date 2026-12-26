import Blooming.SignedSource
namespace Bloom.Signed
open MachineGraph
open SingleCut (Instance)
variable {n : Nat} (I : Instance n)

def Flips (d : Nat) : Prop :=
  ∃ y, Count (Move I) (fun _ _ => 1) I.start y d ∧ won I y
def Bound (x : Node n) (k : Nat) :=
  (∃ d, Flips I d ∧ d+2 ≤ k) ∨ x = start n ∨
    (plain x ∧ ∃ d, Count (Move I) (fun _ _ => 1) I.start (raw x) d ∧ d+1 ≤ k)

theorem budget_step {x y : Node n} {k : Nat} (a : adjacent I x y)
    (p : Bound I x k) : Bound I y (k+1) := by
  have s : ¬ plain (start n) := by simp [plain,start]
  have t : ¬ plain (stop n) := by simp [plain,stop]
  have ne : start n ≠ stop n := by
    intro h
    have e := congrFun h (tagS n)
    simp [start,stop,tagS,tagT] at e
  rcases p with ⟨d,f,l⟩|eq|⟨hx,d,r,l⟩
  · exact .inl ⟨d,f,by omega⟩
  · subst x
    rcases a with ⟨rfl,_⟩|(⟨_,hy,v⟩|⟨j,_⟩|⟨j,_⟩)|(⟨_,j,_⟩|⟨_,j,_⟩|⟨_,_,_,j⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨hy,0,by rw [v]; exact .stay _,by omega⟩)
    all_goals contradiction
  · rcases a with ⟨rfl,_⟩|(⟨rfl,_⟩|⟨_,hy,e⟩|⟨_,_,w,_⟩)|(⟨eq,_⟩|⟨hy,_,e⟩|⟨_,_,_,rfl⟩)
    · exact .inr (.inr ⟨hx,d,r,by omega⟩)
    · contradiction
    · exact .inr (.inr ⟨hy,d+1,r.trans (Count.single e),by omega⟩)
    · exact .inl ⟨d,⟨raw x,r,w⟩,by omega⟩
    · exact .inr (.inl eq)
    · exact .inr (.inr ⟨hy,d+1,r.trans (Count.single (swap_move e)),by omega⟩)
    · contradiction

theorem extract {k : Nat}
    (path : Count (adjacent I) (fun _ _ => 1) (start n) (stop n) k) :
    ∃ d, Flips I d ∧ d+2 ≤ k := by
  have rule {x y : Node n} {a b : Nat}
      (p : Count (adjacent I) (fun _ _ => 1) x y a) (h : Bound I x b) :
      Bound I y (b+a) := by
    induction p generalizing b with
    | stay => exact h
    | step e _ ih => rw [← Nat.add_assoc];exact ih (budget_step I e h)
  have q := rule (b:=0) path (.inr (.inl rfl))
  rw [Nat.zero_add] at q
  rcases q with r|eq|⟨p,_⟩
  · exact r
  · have l := congrFun eq (tagS n)
    simp [stop,start,tagS,tagT] at l
  · simp [plain,stop] at p

theorem enter {d : Nat} (p : Flips I d) :
    Count (adjacent I) (fun _ _ => 1) (start n) (stop n) (d+2) := by
  obtain ⟨y,w,h⟩ := p
  have go {x z : Logic.Word n} {k : Nat} (c : Count (Move I) (fun _ _ => 1) x z k) :
      Count (adjacent I) (fun _ _ => 1) (embed x) (embed z) k ∧
      (ok I x → ok I z) := by
    induction c with
    | stay => exact ⟨.stay _,id⟩
    | step e _ ih =>
      refine ⟨.step ?_ ih.1,fun _ => ih.2 e.2.1⟩
      exact .inr (.inl (.inr (.inl ⟨row_plain _,row_plain _,by rwa [raw_embed,raw_embed]⟩)))
  obtain ⟨c,b⟩ := go w
  rw [show d+2 = 1+(d+1) by omega]
  refine .step (y:=embed I.start) (.inr (.inl (.inl ⟨rfl,row_plain _,raw_embed _⟩)))
    (c.trans (.single (.inr (.inl (.inr (.inr ⟨row_plain _,?_,?_,rfl⟩))))))
  · rw [raw_embed]; exact b I.legal
  · rw [raw_embed]; exact h

theorem any_length (k : Nat) : Logic.FeasibleCount (register I) k ↔
    (∃ d, Flips I d ∧ d+2 ≤ k) ∧ k % 2 = 1 := by
  rw [spectrum]
  apply and_congr_left
  intro _
  refine ⟨extract I,?_⟩
  rintro ⟨d,h,l⟩
  have pad (a : Nat) : Count (adjacent I) (fun _ _ => 1) (stop n) (stop n) a := by
    induction a with
    | zero => exact .stay _
    | succ a ih =>
      rw [Nat.add_comm a 1]
      exact .step (y:=stop n) (.inl ⟨rfl,.inr (.inl rfl)⟩) ih
  have w := (enter I h).trans (pad (k-(d+2)))
  rwa [Nat.add_sub_of_le l] at w

end Bloom.Signed
