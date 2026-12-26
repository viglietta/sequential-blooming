import Blooming.RealSpaceExact
import Blooming.Seams

namespace Bloom.Search.RealSpace.FlatNet
open Spatial Polynomial
variable {n : Nat} {r : Packet n} {d : Solid n}

def endpoint (q : List Test) : Sentence :=
  .conj (.neg (.pos (Code.one.sub Code.Xcode))) (Sentence.combine q)

theorem endpoint_ok (q : List Test) :
    (endpoint q).succeeds = true ↔ ∀ u ∈ q, u.holds time.finish := by
  have e : (endpoint q).Rep
      (.conj (.neg (.pos (1-X))) (Formula.combine q)) :=
    .conj (.neg (.pos (Code.rep_one.sub Code.rep_X))) (Sentence.combine_rep q)
  rw [e.succeeds,Formula.succeeds_iff]
  simp only [Formula.run,eval_sub,eval_one,eval_X,Formula.combine_ok,not_lt,sub_nonpos]
  constructor
  · rintro ⟨t,ht,k⟩
    have eq : t = time.finish := Subtype.ext (le_antisymm t.property.2 ht)
    exact eq ▸ k
  · exact fun k => ⟨time.finish,le_rfl,k⟩

def bad (r : Packet n) (m : Mode) (i : Fin n) : Bool :=
  (systems r m (toggle (flat n) i) i).any fun q => (endpoint q).succeeds

theorem bad_iff (rep : Represents r d) (m : Mode) (i : Fin n) :
    bad r m i = true ↔ ∃ p q, Violation d m (toggle (flat n) i) i time.finish p q := by
  rw [← raw_ok rep]
  simp only [bad,List.any_eq_true,endpoint_ok,systems,List.mem_map,Any]
  constructor
  · rintro ⟨_,⟨u,h,rfl⟩,k⟩
    obtain ⟨v,a⟩ := (block_ok u _).mp k
    exact ⟨v,u,h,a⟩
  · rintro ⟨v,u,h,k⟩
    exact ⟨block u,⟨u,h,rfl⟩,(block_ok u _).mpr ⟨v,k⟩⟩

def accepts (r : Packet n) (m : Mode) : Bool :=
  !(List.finRange n).any (bad r m)

theorem accepts_iff (rep : Represents r d) (m : Mode) :
    accepts r m = true ↔
      ∀ i : Fin n, ∀ p q, ¬Violation d m (toggle (flat n) i) i time.finish p q := by
  simp [accepts,bad_iff rep]

theorem strict (rep : Represents r d) :
    accepts r .strict = true ↔ d.Net := by
  rw [accepts_iff rep,d.net_iff]
  simp only [Violation,Clock.endpoint,toggle_self,before,Motion.Touch]
  constructor
  · intro h p q hit
    by_contra g
    obtain ⟨i,e⟩ := Solid.breaker (s:=flat n) hit g
    exact h i p q ⟨⟨p.mem,by simp⟩,⟨q.mem,by simp⟩,e _ hit,hit⟩
  · rintro h i p q ⟨_,_,apart,hit⟩
    exact apart (d.place_glued _ p q (h p q hit))

theorem weak (rep : Represents r d) :
    accepts r .weak = true ↔ d.motion.Clear (time.rest (flat n)) := by
  rw [accepts_iff rep]
  simp only [Violation,Clock.endpoint,toggle_self,before]
  constructor
  · rintro h p q ⟨ne,hp,hq⟩ hit
    have pos : 0 < n := by
      by_contra e
      exact ne (Fin.ext (by have := p.face.isLt; have := q.face.isLt; omega))
    exact h ⟨0,pos⟩ p q ⟨⟨p.mem,fun _ => hp⟩,⟨q.mem,fun _ => hq⟩,ne,hit⟩
  · rintro h i p q ⟨⟨_,hp⟩,⟨_,hq⟩,ne,hit⟩
    exact h p q ⟨ne,hp rfl,hq rfl⟩ hit


end Bloom.Search.RealSpace.FlatNet
