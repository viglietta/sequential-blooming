import Blooming.JobDataBase

namespace Bloom.Search.Binary.Turn.Job
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → Job}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

variable {a b k : X → Nat}

theorem minus (u : Len w a) (v : Len w b) : Len w (fun x => a x - b x) :=
  (u.drop v).len.change fun _ => by simp [rep]

def up (u : Job) : Face u.n → Face u.n :=
  Fin.cases 0 u.d.packet.tree.parent

theorem upFast (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Idx w (fun x => up (j x) (g x)) := by
  let i (x : X) : Fin (j x).n := ⟨(g x).val-1,by
    have := (g x).isLt
    have := (j x).i.isLt
    omega⟩
  have h : Idx w i := minus hg (Len.const 1)
  have p := parent (f:=i) hj h
  apply Fast.change ((Fast.eq hg (Len.const 0)).branch (Len.const 0) p)
  intro x
  have e (u : Job) (z : Face u.n) (y : Fin u.n) (hy : y.val = z.val - 1) :
      (if decide (rep z.val = rep 0) then rep 0 else rep (u.d.packet.tree.parent y).val) =
      rep (up u z).val := by
    cases z using Fin.cases with
    | zero => rfl
    | succ z =>
      have yz : y = z := Fin.ext (by simpa using hy)
      simp [up,yz,rep,List.replicate_succ]
  exact e _ _ _ rfl

private abbrev Runner := (u : Job) × Face u.n

private def reg (u : Job) (i : Face u.n) :=
  pairWords u.word (unary i.val ++ rep (u.n - i.val))

private def output (p : Runner) := reg p.1 p.2
private def tick (p : Runner) : Runner := ⟨p.1,up p.1 p.2⟩

private theorem width (u : Job) (i : Face u.n) :
    (reg u i).length = 2*u.word.length + u.n + 2 := by
  simp only [reg,pairWords_length,List.length_append,unary_length,rep,List.length_replicate]
  have := i.isLt
  omega

private theorem write (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => reg (j x) (g x)) :=
  hj.pair (hg.code.cat (minus (size hj) hg))

private theorem read (h : Fast w (fun x => reg (j x) (g x))) :
    Fast w (fun x => (j x).word) ∧ Idx w g := by
  unfold reg at h
  exact ⟨first h,(second h).tally.change fun _ => by simp only [count_unary]⟩

private theorem run : Fast output (fun p => output (tick p)) := by
  obtain ⟨h,k⟩ := read (w:=output) (j:=Sigma.fst) (g:=Sigma.snd) (Fast.self output)
  exact write h (upFast h k)

private theorem tick_eq (u : Job) (m : Nat) (i : Face u.n) :
    tick^[m] (⟨u,i⟩ : Runner) = ⟨u,(up u)^[m] i⟩ := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply]; exact ih _

private theorem run_eq (u : Job) (m : Nat) (i : Face u.n) :
    output (tick^[m] (⟨u,i⟩ : Runner)) = reg u ((up u)^[m] i) := by
  rw [tick_eq]
  rfl

theorem ancestor (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (hk : Len w k) :
    Idx w (fun x => (up (j x))^[k x] (g x)) := by
  have init : Fast w (fun x => output ⟨j x,g x⟩) := write hj hg
  have q := iterateFast (e:=output) (step:=tick) (start:=fun x : X => ⟨j x,g x⟩) run 0
    (fun p => by simp only [output,tick,width,Nat.add_zero,le_refl]) init hk
  have h : Fast w (fun x => reg (j x) ((up (j x))^[k x] (g x))) := by
    exact q.change (fun x => run_eq (j x) (k x) (g x))
  exact (read (j:=j) (g:=fun x => (up (j x))^[k x] (g x)) h).2

end Bloom.Search.Binary.Turn.Job
