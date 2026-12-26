import Blooming.LayerRows

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

def pairs (s t : List Row) := s.flatMap (fun a => t.map (Row.combine a))

theorem length_pairs (s t : List Row) : (pairs s t).length = s.length * t.length := by
  induction s with
  | nil => simp [pairs]
  | cons a s ih =>
    rw [show pairs (a::s) t = t.map (Row.combine a) ++ pairs s t by rfl,List.length_append,
      List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pair_entry (s t : List Row) (i j : Nat) (p : i < s.length) (q : j < t.length) :
    (pairs s t)[t.length*i + j]? = some (s[i].combine t[j]) := by
  induction s generalizing i with
  | nil => simp at p
  | cons a s ih =>
    rw [show pairs (a::s) t = t.map (Row.combine a) ++ pairs s t by rfl]
    cases i with
    | zero =>
      rw [Nat.mul_zero,zero_add,List.getElem?_append_left (by simpa using q),
        List.getElem?_eq_getElem (by simpa using q),List.getElem_map,List.getElem_cons_zero]
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [List.length_map];omega),
        List.length_map,show t.length*i+t.length+j-t.length = t.length*i+j by omega,
        ih i (by simpa using p)]
      rfl

variable {s : X → List Row}

theorem TableOK.pair (h : TableOK w s) : TableOK w (fun x => pairs (s x) (s x)) := by
  refine ⟨(h.len.mul h.len).change (fun _ => by simp only [length_pairs]),?_⟩
  intro i e
  obtain ⟨a,p,ha⟩ := h.get (quotient e h.len)
  obtain ⟨b,q,hb⟩ := h.get (remainder e h.len)
  refine ⟨_,p.combine q,?_⟩
  intro x hx
  have bound : i x < (s x).length * (s x).length := by rwa [length_pairs] at hx
  have pos : 0 < (s x).length := Nat.pos_of_ne_zero fun z => by simp [z] at bound
  have lo := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have hi := Nat.mod_lt (i x) pos
  have eq := pair_entry (s x) (s x) _ _ lo hi
  rw [Nat.div_add_mod,List.getElem?_eq_getElem hx] at eq
  rw [ha x lo,hb x hi]
  exact (Option.some.inj eq).symm

theorem TableOK.projected (h : TableOK w s) : TableOK w (fun x => (s x).map Row.vanish) := by
  refine ⟨h.len.change (fun _ => by simp),?_⟩
  intro i e
  obtain ⟨a,p,ha⟩ := h.get e
  refine ⟨_,p.vanish,?_⟩
  intro x hx
  rw [List.getElem_map,ha x (by simpa using hx)]

theorem TableOK.elim (h : TableOK w s) : TableOK w (fun x => eliminate (s x)) :=
  h.projected.append h.pair

theorem TableOK.reduce (h : TableOK w s) : TableOK w (fun x => RealSpace.reduce (s x)) :=
  h.elim.elim.elim

end
end Bloom.Search.RealSpace.Radical.Layer
