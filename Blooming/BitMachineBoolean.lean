import Blooming.BitMachineCan

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)

namespace Can
variable {X Y : Type} {w : X → Word} {v : Y → Word} {p q : X → Prop}
namespace Side

def wait (b : Bool) (u : Word) : Word := false::b::u
def pass (b : Bool) (v : Word) := if v.headD false then v else wait b v
def advance (a b : Word → Word) (z : Word) :=
  if (z.drop 1).headD false then pass true (a (z.drop 2)) else pass false (b (z.drop 2))
def start (a b : Word → Word) (z : Word) :=
  if z.headD false then wait true (a (z.drop 1)) else wait false (b (z.drop 1))

theorem start_fast {a b} (u : PolyTime a) (v : PolyTime b) : PolyTime (start a b) := by
  have t := drop_poly polyTime_id (const_poly [true])
  exact cond_poly polyTime_id (cat_poly (const_poly [false,true]) (u.comp t))
    (cat_poly (const_poly [false,false]) (v.comp t))

theorem advance_fast {a b} (u : PolyTime a) (v : PolyTime b) : PolyTime (advance a b) := by
  have t := drop_poly polyTime_id (const_poly [true,true])
  have l := u.comp t
  have r := v.comp t
  exact cond_poly (drop_poly polyTime_id (const_poly [true]))
    (cond_poly l l (cat_poly (const_poly [false,true]) l))
    (cond_poly r r (cat_poly (const_poly [false,false]) r))

theorem history {a b v k y} (t : Bool)
    (h : Cycle.Trace (if t then a else b) k v y) :
    Cycle.Trace (advance a b) (k+2) (wait t v) y := by
  generalize e : (if t then a else b) = f at h
  induction h with
  | finish sm out =>
    refine .finish (by simp only [List.length_cons] at *;omega) ?_
    subst f
    cases t <;> simp [advance] at out ⊢ <;> rw [out] <;> rfl
  | next sm out _ ih =>
    refine .next (by simp only [List.length_cons] at *;omega) ?_ ih
    subst f
    cases t <;> simp [advance] at out ⊢ <;> rw [out] <;> rfl

theorem union {L M : Complexity.Language} (l : TapeSpace.InPSPACE L)
    (r : TapeSpace.InPSPACE M) :
    ∃ N : Complexity.Language, TapeSpace.InPSPACE N ∧
      ∀ z, (N (true::z) ↔ L z) ∧ (N (false::z) ↔ M z) := by
  obtain ⟨a⟩ := Alternatives.exists_routine l
  obtain ⟨b⟩ := Alternatives.exists_routine r
  let ans (z : Word) := if z.headD false then a.answer (z.drop 1) else b.answer (z.drop 1)
  have k := ((PolynomialBound.power a.c a.k).add
    (PolynomialBound.power b.c b.k)).add (PolynomialBound.constant 2)
  refine ⟨_,Cycle.space (L:=ans) (start_fast a.init_time b.init_time)
    (advance_fast a.step_time b.step_time) k ?_,fun z => ⟨a.spec z,b.spec z⟩⟩
  intro z
  have short : (z.drop 1).length ≤ z.length := by simp
  simp only [start,ans]
  split
  · exact history true (Plan.larger (a.trace _)
      ((powerBound_mono _ _ short).trans (Nat.le_add_right _ _)))
  · exact history false (Plan.larger (b.trace _)
      ((powerBound_mono _ _ short).trans (Nat.le_add_left _ _)))

end Side

theorem or (u : Can w p) (v : Can w q) : Can w (fun x => p x ∨ q x) := by
  obtain ⟨L,l,a⟩ := u
  obtain ⟨M,m,b⟩ := v
  obtain ⟨N,n,h⟩ := Side.union l m
  have t : Fast w (fun x => pack [true::w x,false::w x]) :=
    (Fast.const [true]).cat (((Fast.const [true]).cat (Fast.self _)).pair
      ((Fast.const [true]).cat (((Fast.const [false]).cat (Fast.self _)).pair (Fast.const []))))
  apply map (Alternatives.closed n) t
  intro x
  simp [accept_iff,(h _).1,(h _).2,a,b]

theorem and (u : Can w p) (v : Can w q) : Can w (fun x => p x ∧ q x) :=
  (u.not.or v.not).not.change fun _ => by tauto

theorem imp (u : Can w p) (v : Can w q) : Can w (fun x => p x → q x) :=
  (u.not.or v).change fun _ => by tauto

theorem exists_list {α : Type} {f : α → X → Prop} (l : List α)
    (h : ∀ a ∈ l, Can w (f a)) : Can w (fun x => ∃ a ∈ l, f a x) := by
  induction l with
  | nil => exact (const False).change fun _ => by simp
  | cons a l ih =>
    exact ((h a List.mem_cons_self).or (ih (fun b m => h b (List.mem_cons_of_mem _ m)))).change
      fun x => by simp

theorem exists_fin {α : Type} [Finite α] {f : α → X → Prop} (h : ∀ a, Can w (f a)) :
    Can w (fun x => ∃ a, f a x) := by
  let := Fintype.ofFinite α
  exact (exists_list Finset.univ.toList (f:=f) (fun a _ => h a)).change fun _ => by simp

theorem forall_fin {α : Type} [Finite α] {f : α → X → Prop} (h : ∀ a, Can w (f a)) :
    Can w (fun x => ∀ a, f a x) :=
  (exists_fin (f:=fun a x => ¬ f a x) (fun a => (h a).not)).not.change fun _ => by simp

end Can
end Bloom.Search.Binary.Turn
