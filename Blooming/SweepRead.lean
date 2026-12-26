import Blooming.SweepIssue

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
variable {n : Nat}

def climb (parent : Fin n → Fin (n+1)) : Nat → Fin (n+1) → List (Fin n)
  | 0, _ => []
  | k+1, f => Fin.cases [] (fun i => climb parent k (parent i) ++ [i]) f

theorem rebuild (g : Tree n) (f : Fin (n+1)) : climb g.parent n f = g.path f := by
  have h : (g.path f).length ≤ n := by
    simpa using (g.once f).length_le_card
  suffices ∀ k f, (g.path f).length ≤ k → climb g.parent k f = g.path f from this n f h
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa [climb] using (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx)).symm
  | succ k ih =>
    intro x hx
    cases x using Fin.cases with
    | zero => simp [climb,g.root]
    | succ i =>
      rw [g.step] at hx ⊢
      simp only [List.length_append,List.length_singleton] at hx
      simp only [climb,Fin.cases_succ,ih (g.parent i) (by omega)]

def packet (a : Raw n) : Option (Packet n) :=
  let path := climb a.parent n
  if h : path 0 = [] ∧ ∀ i : Fin n, path i.succ = path (a.parent i) ++ [i] then
    some ⟨a.data,⟨a.parent,path,h.1,h.2⟩⟩
  else none

theorem packet_ok (p : Packet n) : packet (extract p) = some p := by
  have a : (extract p).parent = p.tree.parent := rfl
  simp only [packet,a,funext (rebuild p.tree),data_extract]
  rw [dite_eq_left ⟨p.tree.root,p.tree.step⟩]

def readMask (n : Nat) (w : Word) : Pose n := fun i => !(w[i.val]?.getD false)

theorem read_mask (s : Pose n) : readMask n (Bridge.hinges s) = s := by
  funext i
  simp [readMask,Bridge.hinges,i.isLt]

abbrev Method := ∀ {k}, Packet k → Mode → Pose k → Fin k → Bool

def request (F : Method) (mode : Mode) (p : Σ k, Raw k) (a b : Word) : Bool :=
  let s := readMask p.1 a
  let t := readMask p.1 b
  match packet p.2, candidate s t with
  | some r, some i => F r mode s i
  | _,_ => false

def routine (F : Method) (mode : Mode) (w : Word) :=
  request F mode (parse (firstWord w)) (firstWord (secondWord w)) (secondWord (secondWord w))

theorem routine_ok (F : Method) (mode : Mode) (d : Target.Drawing n) (s : Pose n) (i : Fin n) :
    routine F mode (code d.word s (toggle s i)) = F d.packet mode s i := by
  simp only [routine,code,firstWord_pair,secondWord_pair,parse_ok]
  simp only [request,read_mask,packet_ok,(candidate_eq s _ i).mpr rfl]

end Bloom.Search.Binary.Turn
