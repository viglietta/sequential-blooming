import Blooming.UniformSignTree
import Blooming.BitMachine

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

open SectionF.RegisteredListFold (encodeList)

inductive Ctor | rat | root | add | sub | mul | inv
  deriving Fintype

def ctor : K → Ctor
  | .rat _ => .rat
  | .root _ => .root
  | .add .. => .add
  | .sub .. => .sub
  | .mul .. => .mul
  | .inv _ => .inv

def value : K → ℚ
  | .rat q | .root q => q
  | _ => 0

noncomputable def token (x : K) : Word := pairWords (mark (ctor x)) (Binary.rational (value x))

def childK : K → Port → K
  | .add a _,.a | .sub a _,.a | .mul a _,.a | .inv a,.a => a
  | .add _ b,.b | .sub _ b,.b | .mul _ b,.b => b
  | _,_ => .rat 0

abbrev point (x : K) := readPath childK x

def key {X : Type} (w : X → Word) (a : X × List Port) := pairWords (w a.1) (route a.2)

def Local {X : Type} (w : X → Word) (x : X → K) :=
  Fast (key w) (fun a => token (point (x a.1) a.2))

def Dictionary {X : Type} (w : X → Word) (l : X → List ℚ) :=
  Fast w (fun a => encodeList ((l a).map Binary.rational))

structure Scalar {X : Type} (w : X → Word) (x : X → K) (l : X → List ℚ) : Prop where
  localK : Local w x
  dict : Dictionary w l
  cover : ∀ a, (x a).roots ⊆ l a
  compact : Machine.Compact w x l

theorem embed_point (x : K) (p : List Port) :
    readPath (Tree.down 0) (embed x) p = embed (point x p) := by
  induction p with
  | nil => rfl
  | cons p l ih =>
    simp only [point,readPath] at ih ⊢
    rw [ih]
    cases readPath childK x l <;> cases p <;> rfl

end Bloom.Search.RealSpace.Radical.Uniform
