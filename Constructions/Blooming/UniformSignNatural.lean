import Blooming.UniformSignWalk

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

inductive Shape
  | lit (pos neg den : Bool)
  | add | sub | mul | choose
  deriving Fintype

def shape : Code → Nat → Shape
  | .lit q,i => .lit (q.num.toNat.testBit i) ((-q.num).toNat.testBit i) (q.den.testBit i)
  | .add ..,_ => .add
  | .sub ..,_ => .sub
  | .mul ..,_ => .mul
  | .choose ..,_ => .choose

def son : Code → Port → Code
  | .add a _,.a | .sub a _,.a | .mul a _,.a | .choose a ..,.a => a
  | .add _ b,.b | .sub _ b,.b | .mul _ b,.b | .choose _ b ..,.b => b
  | .choose _ _ c _,.yes => c
  | .choose _ _ _ d,.no => d
  | _,_ => .lit 0

abbrev subcode (c : Code) := readPath son c

inductive Tag
  | start
  | probePart (i : Part)
  | probeTie (i : Part)
  | ordinary (i : Part)
  | product (i j : Part)
  | tie (i : Part)
  | tiny (b : Bool)
  deriving Fintype

def tinyFlag (t o : Ordering) : Part → Bool
  | .pos => decide (o = t)
  | .neg => false
  | .den => true

def Tag.cursor (t : Ordering) (c : Code) : Tag → Cursor
  | .start => test c t
  | .probePart i => .atPart i (probe c t)
  | .probeTie i => .tie i c (flag .lt t) (flag .eq t)
  | .ordinary i => .atPart i c
  | .product i j => .factor i (son c .a) j (son c .b)
  | .tie i => .tie i (son c .a) (son c .b) (son c .yes)
  | .tiny b => .simple (if b then 1 else 0)

def readTag : Tag → Shape → Bool → Label
  | .tiny b,_,z => .lit (b && z)
  | .product ..,_,_ => .op true
  | .ordinary .pos,.lit p ..,_ => .lit p
  | .ordinary .neg,.lit _ n _,_ => .lit n
  | .ordinary .den,.lit _ _ d,_ => .lit d
  | .ordinary _,.choose,_ => .cond
  | .ordinary .den,_,_ => .op true
  | .ordinary _,_,_ => .op false
  | _,_,_ => .cond

abbrev Move := Tag × Option Port

def skip (i : Part) (p : Port) : Move := (.ordinary i,some p)

def jump (t : Ordering) : Tag → Shape → Port → Move
  | .start,_,.a => (.probePart .pos,none)
  | .start,_,.b => (.probePart .neg,none)
  | .start,_,.no => (.tiny true,none)
  | .probePart _,_,.a | .probeTie _,_,.b => (.ordinary .pos,none)
  | .probePart _,_,.b | .probeTie _,_,.a => (.ordinary .neg,none)
  | .probePart i,_,.yes => (.probeTie i,none)
  | .probePart i,_,.no => (.tiny (tinyFlag t .gt i),none)
  | .probeTie i,_,.yes => (.tiny (tinyFlag t .eq i),none)
  | .probeTie i,_,.no => (.tiny (tinyFlag t .lt i),none)
  | .tie _,_,.a => skip .neg .a
  | .tie _,_,.b => skip .pos .a
  | .tie i,_,.yes => skip i .yes
  | .tie i,_,.no => skip i .b
  | .product i _,_,.a => skip i .a
  | .product _ j,_,.b => skip j .b
  | .ordinary _,.lit ..,_ => (.tiny false,none)
  | .ordinary _,.choose,.a => skip .pos .a
  | .ordinary _,.choose,.b => skip .neg .a
  | .ordinary i,.choose,.yes => (.tie i,none)
  | .ordinary i,.choose,.no => skip i .no
  | .ordinary .den,_,.a => skip .den .a
  | .ordinary .den,_,.b => skip .den .b
  | .ordinary i,.add,.a | .ordinary i,.sub,.a => (.product i .den,none)
  | .ordinary i,.add,.b => (.product .den i,none)
  | .ordinary .pos,.sub,.b => (.product .den .neg,none)
  | .ordinary .neg,.sub,.b => (.product .den .pos,none)
  | .ordinary i,.mul,.a => (.product i .pos,none)
  | .ordinary .pos,.mul,.b => (.product .neg .neg,none)
  | .ordinary .neg,.mul,.b => (.product .pos .neg,none)
  | _,_,_ => (.tiny false,none)

def display (t : Ordering) (c : Code) (m : Move) :=
  m.1.cursor t (match m.2 with | none => c | some p => son c p)

theorem jump_ok (t : Ordering) (c : Code) (j : Tag) (i : Nat) (p : Port) :
    (display t c (jump t j (shape c i) p)).expr =
      ((j.cursor t c).head.down p).expr := by
  cases j with
  | ordinary a => cases a <;> cases c <;> cases p <;> rfl
  | probePart a | probeTie a => cases p <;> cases a <;> cases t <;> rfl
  | _ => cases p <;> rfl

theorem read_ok (t : Ordering) (c : Code) (j : Tag) (i : Nat) :
    readTag j (shape c i) (decide (i=0)) = lookup (j.cursor t c).expr [] i := by
  cases j with
  | ordinary a => cases a <;> cases c <;> rfl
  | probePart i => cases i <;> rfl
  | tiny b =>
    change Label.lit (b && decide (i=0)) = .lit ((if b then 1 else 0 : Nat).testBit i)
    cases b <;> cases i <;> simp [Nat.testBit_succ]
  | _ => rfl

end Bloom.Search.RealSpace.Radical.Uniform
