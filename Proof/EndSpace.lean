import EndSolve
import Blooming.SearchClocks

namespace Bloom.Search.RealSpace.FlatNet
open Binary Binary.Gen Binary.Turn Complexity Bridge
open Radical.EndpointLayer
open ConvexUnfolding.SectionI.Reg (rep)

theorem single (m : Mode) :
    ∃ L : Complexity.Language, TapeSpace.InPSPACE L ∧
    ∀ n (r : Packet n) (vs : List Target.PointQ) (i : Fin n),
      L (Turn.code (Target.code r vs) (toggle (flat n) i) (flat n)) ↔ bad r m i = true := by
  obtain ⟨L,s,h⟩ := exactSpace (j:=id) m (Fast.self EndJob.word)
  refine ⟨L,s,?_⟩
  intro n r vs i
  have g := h (⟨n,⟨r,vs⟩,toggle (flat n) i,i⟩ : EndJob)
  simp only [id_eq,EndJob.word,RawDrawing.word,toggle_self] at g
  exact g

private theorem render {X : Type} {w : X → Complexity.Word} {n : X → Nat}
    {s : ∀ x, Pose (n x)} (l : Len w n) (t : Bit (more w n) fun a => !(s a.1 a.2)) :
    Fast w (fun x => Bridge.hinges (s x)) := by
  apply Fast.change (loop l t)
  intro x
  rw [Bridge.hinges,List.ofFn_eq_map]
  suffices ∀ z : List (Fin (n x)), (z.flatMap fun j => [!(s x j)]) =
      z.map (fun j => !(s x j)) from this _
  intro z
  induction z <;> simp [*]

private theorem write {X : Type} {w f : X → Complexity.Word} {n : X → Nat}
    {i : ∀ x, Fin (n x)} (u : Fast w f) (l : Len w n) (hi : Idx w i) :
    Fast w (fun x => Turn.code (f x) (toggle (flat (n x)) (i x)) (flat (n x))) := by
  refine u.pair (Fast.pair (render (s:=fun x => toggle (flat (n x)) (i x)) l ?_)
    (render (s:=fun x => flat (n x)) l (Bit.const false)))
  apply Fast.change (Idx.eq (f:=fun a : Mark n => a.2) (g:=fun a => i a.1)
    (idx w n) (hi.lift n))
  intro a
  by_cases h : a.2 = i a.1 <;> simp [toggle,flat,h]

private theorem length {n : Nat} (r : Packet n) (vs : List Target.PointQ) :
    (parse (Target.code r vs)).1 = n := by
  have h : n ≤ (Target.code r vs).length := by
    have u := values_bound r
    change _ ≤ (Target.natural n ++ Target.natural vs.length ++
      vs.flatMap Target.point ++ supports r ++ Binary.hinges r).length
    simp only [List.length_append]
    omega
  change min _ _ = _
  rw [min_eq_left]
  · simp only [Target.code,List.append_assoc,first_natural]
  · simpa only [Target.code,List.append_assoc,first_natural] using h

theorem space (m : Mode) :
    ∃ L : Complexity.Language, TapeSpace.InPSPACE L ∧
    ∀ n (r : Packet n) (vs : List Target.PointQ),
      L (Target.code r vs) ↔ accepts r m = true := by
  let X := (n : Nat) × RawDrawing n
  let n (a : X) := a.1
  let w (a : X) := a.2.word
  have h : Len w n := by
    refine ⟨Driver.width,Driver.width_time,fun a => ?_⟩
    simp only [w,RawDrawing.word,Driver.width,length,n,rep]
  obtain ⟨L,s,e⟩ := single m
  have u : Can (more w n) (fun a => bad a.1.2.packet m a.2 = true) := by
    have k := write (i:=fun a : Mark n => a.2) ((Fast.self w).lift n) (h.lift n) (idx w n)
    exact Can.map s k (fun a => e _ _ _ _)
  obtain ⟨K,sk,p⟩ := (Radical.EndpointLayer.bounded h u).not
  refine ⟨K,sk,fun n r vs => ?_⟩
  rw [show Target.code r vs = w ⟨n,⟨r,vs⟩⟩ from rfl,p]
  simp [accepts]
  rfl

end Bloom.Search.RealSpace.FlatNet
