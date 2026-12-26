import Blooming.UniformSignLiteral
import Blooming.UniformSignTape

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (mapWith_spec mapWith_polyTime)
open SectionI.Reg3 (encodeList_append)

noncomputable section
variable {X : Type} {w b : X → Word} {x : X → K} {q : X → ℚ} {l : X → List ℚ}

def symbol (t : Ctor) (v : Stamp) : Chip :=
  match t with
  | .rat => .lit v
  | .root => .root v
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .inv => .inv

theorem chip_read (h : Fast w (fun a => token (x a))) (k : Fast w b) :
    Knows w (fun a => chip (Controller.value (b a)) (embed (x a))) := by
  apply Fast.change (changeTag (knowsPair (first h) (stamp_time (second h) k))
    (fun t => symbol t.1 t.2))
  intro a
  dsimp only
  cases x a <;> rfl

theorem env_same (h : Fast w (fun a => token (x a))) (d : Fast w (fun a => Binary.rational (q a))) :
    Knows w (fun a => decide (markRoot (embed (x a)).head = some (q a))) := by
  let f : Ctor × Bool → Bool
    | (.root,e) => e
    | _ => false
  apply Fast.change (changeTag (knowsPair (first h) (equal_rat (second h) d)) f)
  intro a
  dsimp only
  congr 1
  apply Bool.eq_iff_iff.mpr
  cases x a <;> simp [markRoot,embed,Tree.head,ctor,value,f]
  exact decide_eq_true_iff

theorem env_read (h : Fast w (fun a => token (x a))) (k : Fast w b)
    (d : Fast w (fun a => Binary.rational (q a))) :
    Knows w (fun a => bitEnv (Controller.value (b a)) (embed (x a)).head (q a)) := by
  have c (v : ℚ) := stamp_time (q:=fun _ => v) (w:=w) (Fast.const _) k
  have f := knowsPair (knowsPair (c 0) (knowsPair (c 1) (c (-1))))
    (knowsPair (stamp_time d k) (knowsPair (nonpos_time d) (env_same h d)))
  apply Fast.change (changeTag f (fun t =>
    Env.mk t.1.1 t.1.2.1 t.1.2.2 (if t.2.2.1 then t.1.1 else t.2.1) t.2.2.1 t.2.2.2))
  intro a
  dsimp only [bitEnv,Env.map,ground,C.rad]
  simp only [decide_eq_true_eq]
  split <;> rfl

def extended (w : X → Word) (a : X × ℚ) := pairWords (w a.1) (Binary.rational a.2)

theorem mapped {B : Type} [Fintype B] (d : Dictionary w l)
    (f : X → ℚ → B) (a : Knows (extended w) (fun t => f t.1 t.2)) :
    Stream w (fun t => (l t).map (f t)) := by
  obtain ⟨g,u,e⟩ := boxed a
  apply Fast.change (((Fast.self w).pair d).call (mapWith_polyTime _ u))
  intro t
  rw [mapWith_spec]
  simp only [stripe,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro q _
  exact e (t,q)

theorem with_zeroes (d : Dictionary w l) : Dictionary w (fun x => 0 :: (l x ++ [0])) := by
  have z := Fast.const (w:=w) (encodeList [Binary.rational 0])
  apply Fast.change ((Fast.const (Binary.rational 0)).pair (Fast.cat d z))
  intro t
  rw [← encodeList_append,List.map_cons,List.map_append]
  rfl

theorem taps_read (h : Fast w (fun a => token (x a))) (k : Fast w b) (d : Dictionary w l) :
    Stream w (fun a => taps (Controller.value (b a)) (embed (x a)).head (load (l a))) := by
  have z := Fast.self (extended w)
  have s := mapped (with_zeroes d)
    (fun t => bitEnv (Controller.value (b t)) (embed (x t)).head)
    (env_read (h.via Prod.fst (first z)) (k.via Prod.fst (first z)) (second z))
  apply Fast.change s
  intro t
  simp [taps,load,List.map_map,Function.comp_def]

theorem keys_read (d : Dictionary w l) (i : X → Nat) :
    Stream w (fun a => keys (i a) (load (l a))) := by
  have z := mapped d (fun _ _ => Sum.inl (β:=↥pool) Role.test)
    (Fast.const (mark (Sum.inl (β:=↥pool) Role.test)))
  have e := Fast.const (w:=w) (stripe [Sum.inl (β:=↥pool) Role.finish])
  have a := (Fast.const (box (Sum.inl (β:=↥pool) Role.begin))).pair (Fast.cat z e)
  apply Fast.change a
  intro t
  simp only [keys,load,List.map_append,List.map_cons,List.map_nil,slotDigit,
    stripe,← encodeList_append,List.map_map,Function.comp_def]
  rfl

end
end Bloom.Search.RealSpace.Radical.Uniform
