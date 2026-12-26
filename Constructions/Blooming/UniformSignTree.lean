import Blooming.UniformSignAccess

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits

inductive Role
  | begin | num | den
  | low | high | test
  | finish
  deriving Fintype

inductive Kind (A : Type)
  | lit (v : A)
  | root (v : A)
  | inv | add | sub | mul
  | scale (v : A)
  | pick | sign | choose | hole
  deriving Fintype

inductive Tree (A : Type)
  | lit (v : A)
  | root (v : A)
  | inv (x : Tree A)
  | add (x y : Tree A)
  | sub (x y : Tree A)
  | mul (x y : Tree A)
  | scale (v : A) (x : Tree A)
  | pick (g x y : Tree A)
  | sign (x : Tree A)
  | choose (g x y z : Tree A)
  | hole (p : Option Port) (r : Role)

abbrev Term := Tree ℚ
abbrev Stamp := Bool × Bool × Bool

variable {A B : Type}

def stamp (i : Nat) (q : ℚ) : Stamp :=
  (q.num.toNat.testBit i,(-q.num).toNat.testBit i,q.den.testBit i)

def Kind.map (f : A → B) : Kind A → Kind B
  | .lit a => .lit (f a)
  | .root a => .root (f a)
  | .scale a => .scale (f a)
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .inv => .inv
  | .sign => .sign
  | .pick => .pick
  | .choose => .choose
  | .hole => .hole

namespace Tree

def head : Tree A → Kind A
  | .lit a => .lit a
  | .root a => .root a
  | .scale a _ => .scale a
  | .add .. => .add
  | .sub .. => .sub
  | .mul .. => .mul
  | .inv _ => .inv
  | .sign _ => .sign
  | .pick .. => .pick
  | .choose .. => .choose
  | .hole .. => .hole

def down (v : A) : Tree A → Port → Tree A
  | .inv a,.a | .add a _,.a | .sub a _,.a | .mul a _,.a | .scale _ a,.a
  | .pick a ..,.a | .sign a,.a | .choose a ..,.a => a
  | .add _ b,.b | .sub _ b,.b | .mul _ b,.b | .pick _ b _,.b | .choose _ b ..,.b => b
  | .pick _ _ c,.yes | .choose _ _ c _,.yes => c
  | .choose _ _ _ d,.no => d
  | _,_ => .lit v

def map (f : A → B) : Tree A → Tree B
  | .lit a => .lit (f a)
  | .root a => .root (f a)
  | .scale a x => .scale (f a) (map f x)
  | .add x y => .add (map f x) (map f y)
  | .sub x y => .sub (map f x) (map f y)
  | .mul x y => .mul (map f x) (map f y)
  | .inv x => .inv (map f x)
  | .sign x => .sign (map f x)
  | .pick a b c => .pick (map f a) (map f b) (map f c)
  | .choose a b c d => .choose (map f a) (map f b) (map f c) (map f d)
  | .hole p r => .hole p r

def fill (f : Option Port → Role → Tree A) : Tree A → Tree A
  | .lit a => .lit a
  | .root a => .root a
  | .scale a x => .scale a (fill f x)
  | .add x y => .add (fill f x) (fill f y)
  | .sub x y => .sub (fill f x) (fill f y)
  | .mul x y => .mul (fill f x) (fill f y)
  | .inv x => .inv (fill f x)
  | .sign x => .sign (fill f x)
  | .pick a b c => .pick (fill f a) (fill f b) (fill f c)
  | .choose a b c d => .choose (fill f a) (fill f b) (fill f c) (fill f d)
  | .hole p r => f p r

theorem down_map (v : A) (f : A → B) (t : Tree A) (p : Port) :
    map f (down v t p) = down (f v) (map f t) p := by cases t <;> cases p <;> rfl

theorem head_map (f : A → B) (t : Tree A) :
    (map f t).head = t.head.map f := by cases t <;> rfl

theorem down_fill {t : Tree A} (h : t.head ≠ .hole) (v : A)
    (f : Option Port → Role → Tree A) (p : Port) :
    down v (fill f t) p = fill f (down v t p) := by
  cases t <;> cases p <;> first | rfl | exact (h rfl).elim

theorem head_fill {t : Tree A} (h : t.head ≠ .hole) (f : Option Port → Role → Tree A) :
    (fill f t).head = t.head := by
  cases t <;> first | rfl | exact (h rfl).elim
end Tree

def embed : K → Term
  | .rat q => .lit q
  | .root q => .root q
  | .add a b => .add (embed a) (embed b)
  | .sub a b => .sub (embed a) (embed b)
  | .mul a b => .mul (embed a) (embed b)
  | .inv a => .inv (embed a)

def rational : Code → Term
  | .lit q => .lit q
  | .add a b => .add (rational a) (rational b)
  | .sub a b => .sub (rational a) (rational b)
  | .mul a b => .mul (rational a) (rational b)
  | .choose a b c d => .choose (rational a) (rational b) (rational c) (rational d)

theorem rational_down (c : Code) (p : Port) : Tree.down 0 (rational c) p = rational (son c p) := by
  cases c <;> cases p <;> rfl

def summary : Kind Stamp → Shape
  | .lit (a,b,c) => .lit a b c
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | _ => .choose

theorem rational_shape (c : Code) (i : Nat) :
    summary ((rational c).head.map (stamp i)) = shape c i := by cases c <;> rfl

end Bloom.Search.RealSpace.Radical.Uniform
