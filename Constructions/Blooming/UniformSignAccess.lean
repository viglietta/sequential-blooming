import Blooming.UniformSignNatural

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

noncomputable section

structure Ask (A : Type) where
  source : A
  atNode : List Port
  index : Word

def input {A : Type} (w : A → Word) (a : Ask A) :=
  pairWords (w a.source) (pairWords (route a.atNode) a.index)

def Readable {A : Type} (w : A → Word) (c : A → Code) :=
  Knows (input w) (fun a => shape (subcode (c a.source) a.atNode) (Controller.value a.index))

variable {A B : Type} {w : A → Word} {v : B → Word} {c : A → Code}

theorem atZero {f : B → Word} (h : Fast v f) :
    Knows v (fun x => decide (Controller.value (f x) = 0)) := by
  have a := ((h.pair (Fast.const [true])).call SectionI.Reg.unaryClampW_polyTime).eq (Fast.const [])
  have e : Bit v (fun x => decide (Controller.value (f x) = 0)) := by
    apply Fast.change a
    intro x
    dsimp only
    rw [SectionI.Reg.unaryClampW_spec,← GateInit.conv]
    cases Controller.value (f x) <;> simp
  exact dispatch (e:=fun b => [b]) (fun _ _ g => (List.cons.inj g).1) e
    (fun b _ => mark b) fun _ => Fast.const _

abbrev Channel (A : Type) := Ask A × Tag

def encode (w : A → Word) (x : Channel A) := pairWords (input w x.1) (mark x.2)

def advance (c : A → Code) (t : Ordering) (x : Channel A) : Option Port → Channel A
  | none => x
  | some p =>
    let m := jump t x.2 (shape (subcode (c x.1.source) x.1.atNode) (Controller.value x.1.index)) p
    (⟨x.1.source,m.2.toList ++ x.1.atNode,x.1.index⟩,m.1)

theorem advance_time (t : Ordering) (h : Readable w c) :
    Fast (supply (encode w)) (fun x => encode w (advance c t x.1 x.2)) := by
  have a := Fast.self (supply (encode w))
  have b : Fast (supply (encode w)) (fun x => input w x.1.1) := first (first a)
  have k := knowsPair (second (first a)) (Fast.via h (fun x => x.1.1) b)
  apply casesFast (second a) (fun p x => encode w (advance c t x.1 p))
  intro o
  cases o with
  | none => exact first a
  | some p =>
    have u := changeTag k (fun q => jump t q.1 q.2 p)
    have j := (route_push (first (second b)) (changeTag u Prod.snd)).pair (second (second b))
    exact ((first b).pair j).pair (changeTag u Prod.fst)

theorem advance_size (t : Ordering) (c : A → Code) (w : A → Word) (x : Channel A) (p : Option Port) :
    (encode w (advance c t x p)).length ≤
      (encode w x).length + (8 + Fintype.card Tag) := by
  cases p with
  | none => exact Nat.le_add_right _ _
  | some p =>
    simp only [encode,advance,input,pairWords_length,route_size,List.length_append]
    generalize jump _ _ _ _ = m
    have h := mark_length m.1
    have e : m.2.toList.length ≤ 1 := by cases m.2 <;> simp
    omega

def focus (c : A → Code) (t : Ordering) (x : Channel A) :=
  x.2.cursor t (subcode (c x.1.source) x.1.atNode)

theorem advance_ok (t : Ordering) (c : A → Code) (x : Channel A) (p : Port) :
    (focus c t (advance c t x (some p))).expr = child (focus c t x).expr p := by
  rw [← Cursor.head_ok (focus c t x),← Head.down_ok]
  have a := jump_ok t (subcode (c x.1.source) x.1.atNode) x.2 (Controller.value x.1.index) p
  apply Eq.trans _ a
  simp only [focus,advance,display]
  generalize jump _ _ _ _ = m
  cases m.2 <;> rfl

def beginAt (x : Ask A) : Channel A := (⟨x.source,[],x.index⟩,.start)

def position (c : A → Code) (t : Ordering) (x : Ask A) :=
  readPath (fun b p => advance c t b (some p)) (beginAt x) x.atNode

theorem position_time (t : Ordering) (h : Readable w c) :
    Fast (input w) (fun x => encode w (position c t x)) := by
  have a := Fast.self (input w)
  have init : Fast _ (fun x => encode w (beginAt x)) :=
    ((first a).pair ((Fast.const _).pair (second (second a)))).pair (Fast.const (mark Tag.start))
  exact walk (fun _ => rfl) (advance_time t h) _ (advance_size t c w) (first (second a)) init

theorem position_ok (t : Ordering) (c : A → Code) (x : Ask A) :
    (focus c t (position c t x)).expr = follow (test (c x.source) t).expr x.atNode ∧
    (position c t x).1.index = x.index := by
  rcases x with ⟨a,l,i⟩
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons p l ih =>
    exact ⟨(advance_ok t c (position c t ⟨a,l,i⟩) p).trans (congrArg (child · p) ih.1), ih.2⟩

theorem label_time (t : Ordering) (h : Readable w c) :
    Fast (input w) (fun x => label ((test (c x.source) t).oracle x.atNode (Controller.value x.index))) := by
  have a := position_time t h
  have d := first a
  have b := knowsPair (second a) (Fast.via h (fun x => (position c t x).1) d)
  have q := knowsPair b (atZero (second (second d)))
  apply Fast.change (casesFast q (fun k _ => label (readTag k.1.1 k.1.2 k.2)) fun _ => Fast.const _)
  intro x
  dsimp only
  rw [read_ok,Cursor.oracle_ok]
  change label (lookup (focus c t (position c t x)).expr [] _) = _
  rw [(position_ok t c x).1,(position_ok t c x).2]
  rfl

def natural {q : Word → Code} (t : Ordering) (h : Readable id q) :
    Machine.Fast (fun w => (test (q w) t).oracle) := by
  let f := label_time t h
  exact ⟨f.choose,f.choose_spec.1,fun w l bits => f.choose_spec.2 ⟨w,l,bits⟩⟩

end
end Bloom.Search.RealSpace.Radical.Uniform
