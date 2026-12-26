import Blooming.Circuit
import Blooming.Target

namespace Bloom.Signed
open MachineGraph
open SingleCut (Instance Reach)
variable {n : Nat}

def raw (x : Node n) : Logic.Word n := fun i => x ⟨i.val+2,by omega⟩
def embed (a : Logic.Word n) : Node n :=
  row n (fun i => if h : i < n then a ⟨i,h⟩ else false)

theorem raw_embed (a : Logic.Word n) : raw (embed a) = a := by
  funext i
  simp [raw,embed,row,i.isLt]

variable (I : Instance n)
def ok (x : Logic.Word n) := SingleCut.Marked.valid I.nodes x
abbrev Move := SingleCut.Flip (ok I)
def won (x : Logic.Word n) := x I.marked ≠ I.start I.marked
def link (x y : Node n) :=
  (x = start n ∧ plain y ∧ raw y = I.start) ∨
  (plain x ∧ plain y ∧ Move I (raw x) (raw y)) ∨
  (plain x ∧ ok I (raw x) ∧ won I (raw x) ∧ y = stop n)
def adjacent (x y : Node n) := (x = y ∧ Valid x) ∨ link I x y ∨ link I y x

variable {I} {x y : Node n}
theorem symmetry (a : adjacent I x y) : adjacent I y x := by
  rcases a with ⟨rfl,a⟩|e|e
  · exact .inl ⟨rfl,a⟩
  · exact .inr (.inr e)
  · exact .inr (.inl e)

theorem allowed (a : adjacent I x y) : Valid x := by
  rcases a with ⟨_,v⟩|e|e
  · exact v
  · rcases e with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> simp [Valid,a]
  · rcases e with ⟨_,a,_⟩|⟨_,a,_⟩|⟨_,_,_,a⟩ <;> simp [Valid,a]

theorem swap_move {a b : Logic.Word n} (h : Move I a b) : Move I b a := by
  obtain ⟨p,q,i,d,f⟩ := h
  exact ⟨q,p,i,Ne.symm d,fun j h => (f j h).symm⟩

variable (I)
def seen (x : Node n) :=
  if x (tagS n) then True else
  if x (tagT n) then I.canReverse else Reach (Move I) I.start (raw x)

theorem untagged (h : plain x) : seen I x ↔ Reach (Move I) I.start (raw x) := by
  simp [seen,h.1,h.2]

theorem advance (h : link I x y) (a : seen I x) : seen I y := by
  rcases h with ⟨_,p,q⟩|⟨p,q,f⟩|⟨p,_,f,rfl⟩
  · rw [untagged I p,q]; exact .refl _
  · exact (untagged I q).mpr (((untagged I p).mp a).trans (.single f))
  · have u : I.canReverse := ⟨_,(untagged I p).mp a,f⟩
    simp [seen,stop,tagS,tagT,u]

theorem follow (h : adjacent I x y) (a : seen I x) : seen I y ∨ I.canReverse := by
  rcases h with ⟨rfl,_⟩|e|e
  · exact .inl a
  · exact .inl (advance I e a)
  · rcases e with ⟨rfl,_⟩|⟨p,q,f⟩|⟨_,_,_,rfl⟩
    · exact .inl (by simp [seen,start])
    · exact .inl ((untagged I p).mpr (((untagged I q).mp a).trans (.single (swap_move f))))
    · exact .inr (by simpa [seen,stop,tagS,tagT] using a)

theorem trace {a b : Logic.Word n} (h : Reach (Move I) a b) :
    Walk (adjacent I) (embed a) (embed b) := by
  induction h with
  | refl => exact .stay _
  | step e _ ih =>
    apply Walk.step _ ih
    exact .inr (.inl (.inr (.inl ⟨row_plain _,row_plain _,by rwa [raw_embed,raw_embed]⟩)))

theorem legal {a b : Logic.Word n} (h : Reach (Move I) a b) (u : ok I a) : ok I b := by
  induction h with
  | refl => exact u
  | step e _ ih => exact ih e.2.1

theorem reverse_iff : I.canReverse ↔ Walk (adjacent I) (start n) (stop n) := by
  constructor
  · rintro ⟨y,r,w⟩
    have after : ∀ {a b c : Node n}, Walk (adjacent I) a b → adjacent I b c → Walk (adjacent I) a c := by
      intro a b c p e
      induction p with
      | stay => exact .step e (.stay _)
      | step h _ ih => exact .step h (ih e)
    refine .step (y:=embed I.start) (.inr (.inl (.inl ⟨rfl,row_plain _,raw_embed _⟩)))
      (after (trace I r) (.inr (.inl (.inr (.inr ⟨row_plain _,?_,?_,rfl⟩)))))
    · rw [raw_embed]; exact legal I r I.legal
    · rw [raw_embed]; exact w
  · intro p
    have rule : ∀ {a b : Node n}, Walk (adjacent I) a b → seen I a → seen I b ∨ I.canReverse := by
      intro a b h v
      induction h with
      | stay => exact .inl v
      | step e _ ih => exact (follow I e v).elim ih Or.inr
    simpa [seen,stop,tagS,tagT] using rule p (by simp [seen,start])

theorem reuse_gate :
    Reach (SingleCut.Flip (SingleCut.Marked.models I.problem.cnf)) I.initial I.final ↔
      Walk (adjacent I) (start n) (stop n) :=
  (SingleCut.Marked.ncl_iff I.nodes I.marked I.start I.legal).trans (reverse_iff I)

end Bloom.Signed
