import Blooming.UniformSignTools

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

deriving instance Fintype for Port
deriving instance Fintype for Part

variable {A B : Type} {w : A → Word} {l : A → List Port}
noncomputable section

theorem route_size (l : List Port) : (route l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change ((Wire.dir p []) ++ route l).length = _
    rw [List.length_append,Wire.dir_length,List.length_nil,ih,List.length_cons]
    omega

def endCode : Option Port → Word
  | none => []
  | some p => Wire.dir p []

theorem end_inj : Function.Injective endCode := by
  rintro (_|p) (_|q) h
  · rfl
  · cases q <;> contradiction
  · cases p <;> contradiction
  · cases p <;> cases q <;> first | rfl | contradiction

theorem route_break (l : List Port) :
    (route l).take ((route l).length - 2) = route l.dropLast ∧
    (route l).drop ((route l).length - 2) = endCode l.getLast? := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton l p _ =>
    rw [List.dropLast_concat,List.getLast?_concat]
    have e : route (l ++ [p]) = route l ++ Wire.dir p [] := by simp [route]
    rw [e,List.length_append,Wire.dir_length,List.length_nil,show
      (route l).length + (0+2) - 2 = (route l).length by omega,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩

abbrev Path (w : A → Word) (l : A → List Port) := Fast w (fun x => route (l x))

theorem route_pop (h : Path w l) :
    Path w (fun x => (l x).dropLast) ∧ Knows w (fun x => (l x).getLast?) := by
  have n := (h.drop (Len.const 2)).len
  constructor
  · exact (h.take n).change fun x => by rw [List.length_drop]; exact (route_break _).1
  · have e := (h.drop n).change (g:=fun x => endCode (l x).getLast?) fun x => by
      rw [List.length_drop]; exact (route_break _).2
    exact dispatch end_inj e (fun t _ => mark t) fun _ => Fast.const _

theorem route_push {a : A → Option Port} (h : Path w l) (p : Knows w a) :
    Path w (fun x => (a x).toList ++ l x) := by
  apply casesFast p (fun t x => route (t.toList ++ l x))
  intro t
  exact ((Fast.const (route t.toList)).cat h).change fun _ => by simp [route]

def readPath (next : B → Port → B) (x : B) : List Port → B
  | [] => x
  | p::l => next (readPath next x l) p

def supply (e : B → Word) (x : B × Option Port) := pairWords (e x.1) (mark x.2)

def pump (next : B → Option Port → B) (x : B × List Port) :=
  (next x.1 x.2.getLast?,x.2.dropLast)

def wire (e : B → Word) (x : B × List Port) := pairWords (e x.1) (route x.2)

theorem pump_fast {e : B → Word} {next : B → Option Port → B}
    (h : Fast (supply e) (fun x => e (next x.1 x.2))) :
    Fast (wire e) (fun x => wire e (pump next x)) := by
  have a := Fast.self (wire e)
  have b : Path (wire e) Prod.snd := second a
  have j := (first a).pair (route_pop b).2
  exact (h.via (fun x => (x.1,x.2.getLast?)) j).pair (route_pop b).1

theorem pump_many {next : B → Option Port → B} (fix : ∀ x, next x none = x)
    (l : List Port) (x : B) (k : Nat) (m : l.length ≤ k) :
    (pump next)^[k] (x,l) = (readPath (fun b p => next b (some p)) x l,[]) := by
  induction k generalizing l x with
  | zero =>
    rw [show l = [] by simpa using m]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,pump,ih _ _ (by rw [List.length_dropLast]; dsimp; omega)]
    induction l using List.reverseRecOn with
    | nil => simp [readPath,fix]
    | append_singleton l p left =>
      clear left
      rw [List.getLast?_concat,List.dropLast_concat]
      clear m
      induction l with
      | nil => rfl
      | cons q l a =>
        simp only [List.cons_append,readPath,Prod.mk.injEq,and_true] at a ⊢
        rw [a]

theorem walk {e : B → Word} {next : B → Option Port → B} {start : A → B}
    (fix : ∀ x, next x none = x)
    (h : Fast (supply e) (fun x => e (next x.1 x.2)))
    (d : Nat) (size : ∀ x p, (e (next x p)).length ≤ (e x).length + d)
    (v : Path w l) (a : Fast w (fun x => e (start x))) :
    Fast w (fun x => e (readPath (fun b p => next b (some p)) (start x) (l x))) := by
  have b (x : B × List Port) : (wire e (pump next x)).length ≤ (wire e x).length + 2*d := by
    simp only [wire,pump,pairWords_length,route_size,List.length_dropLast]
    have := size x.1 x.2.getLast?
    omega
  have z := iterateFast (start:=fun x => (start x,l x)) (pump_fast h) _ b (a.pair v) v.len
  apply (first z).change
  intro x
  rw [pump_many fix _ _ _ (by rw [route_size];omega)]

end
end Bloom.Search.RealSpace.Radical.Uniform
