import Blooming.UniformSignPacket
import Blooming.SearchSource

namespace Bloom.Search.Binary.Turn.Job
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → Job}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

theorem drawing (hj : Fast w (fun x => (j x).word)) :
    Fast w (fun x => (j x).d.word) := first (g:=fun x =>
      pairWords (Bridge.hinges (j x).s) (Bridge.hinges (toggle (j x).s (j x).i))) hj

theorem masks (hj : Fast w (fun x => (j x).word)) :
    Mask w (fun x => (j x).s) ∧ Mask w (fun x => toggle (j x).s (j x).i) := by
  unfold word code at hj
  exact ⟨first (second hj),second (second hj)⟩

theorem size (hj : Fast w (fun x => (j x).word)) :
    Len w (fun x => (j x).n) :=
  (masks hj).1.len.change fun _ => by simp [Bridge.hinges]

theorem bit (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Bit w (fun x => (j x).s (f x)) := (masks hj).1.test hf

private theorem unique {n : Nat} (i : Fin n) (l : List (Fin n)) (d : l.Nodup) :
    (l.flatMap fun k => if k = i then rep k.val else []) =
      if i ∈ l then rep i.val else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,h⟩ := List.nodup_cons.mp d
    by_cases e : a = i
    · subst a; simp [ih h,na]
    · simp [e,Ne.symm e,ih h]

theorem index (hj : Fast w (fun x => (j x).word)) :
    Len w (fun x => (j x).i.val) := by
  let n x := (j x).n
  let t (p : Mark n) : Fin (j p.1).n := p.2
  have h : Idx (more w n) t := idx w n
  have hm := masks (j:=fun p : Mark n => j p.1) (hj.lift n)
  have same := (hm.1.test h).eq (hm.2.test h)
  apply Fast.change (loop (size hj) (same.branch (Fast.const []) h))
  intro x
  have eq (u : Job) (k : Fin u.n) :
      (if decide ([u.s k] = [toggle u.s u.i k]) then [] else rep k.val) =
      if k = u.i then rep k.val else [] := by
    by_cases e : k = u.i <;> simp [toggle,e]
  simp only [t,eq]
  rw [unique _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

theorem raw (hj : Fast w (fun x => (j x).word)) :
    Fast w (fun x => Binary.tail (j x).d.packet) := by
  apply Fast.change (parse_start.via (fun x => (j x).d.word) (drawing hj))
  intro x
  let d := (j x).d
  have e : d.word = Target.natural (j x).n ++ (Target.natural d.vertices.length ++
      (d.vertices.flatMap Target.point ++ Binary.tail d.packet)) := by
    simp only [Target.Drawing.word,Target.code,List.append_assoc]
    rfl
  have b : d.vertices.length ≤ d.word.length := by
    have v := point_size d.vertices
    rw [e]
    simp only [List.length_append]
    omega
  have h := congrArg number e
  rw [number_read] at h
  change skip (min (number (number d.word).2).1 d.word.length) (number (number d.word).2).2 = _
  rw [h]
  simp only [number_read,min_eq_left b,skip_read]
  rfl

theorem parent (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Len w (fun x => ((j x).d.packet.tree.parent (f x)).val) := by
  have p := (source (raw hj) (size hj)).parent id (Fast.self w) f hf
  simp only [id_eq,parseTail_ok] at p
  exact p

end Bloom.Search.Binary.Turn.Job
