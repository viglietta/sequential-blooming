import Blooming.EmitPlane

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList)
open Target (PointQ)
noncomputable section

abbrev Support := PointQ × ℚ

namespace Support
def base : Support := ((0,-1,0),0)
def roof : Support := ((-1,2,0),4)
def capSeat : Support := ((25,-10,-2),1440)
def fixedC : Support := ((-1215,4230,-162),0)
def fixedE : PointQ := (162,81,900)

def meet (a b c : Support) : PointQ :=
  (Raw.qdot a.1 (Planes.wedge b.1 c.1))⁻¹ •
    (a.2 • Planes.wedge b.1 c.1 + b.2 • Planes.wedge c.1 a.1 + c.2 • Planes.wedge a.1 b.1)

def cap (x y z : PointQ) : Support :=
  let u := Planes.wedge (y-x) (z-x)
  let d := Raw.qdot u x
  (d • u,d*d)

def thinE (η : ℚ) : Support :=
  (1/2:ℚ) • roof + (η * (1/10000000)) • (((15,0,-1),710) : Support)

def thinG (η : ℚ) : Support :=
  let a := (1/2:ℚ) • roof
  let c := (1/4230:ℚ) • fixedC
  a + η • (c - a + (1/10000:ℚ) • (((1,0,0),26) : Support))

end Support

structure Ridge where
  mass : ℚ
  slope : ℚ
  start : ℚ

structure Seed (n : Nat) where
  t : ℚ
  u : ℚ
  rScale : ℚ
  dScale : ℚ
  sScale : ℚ
  cScale : ℚ
  pMix : ℚ
  rMix : ℚ
  cot : ℚ
  csc : ℚ
  probe : PointQ
  lower : ℚ
  upper : ℚ
  axial : ℚ
  item : Fin n → Ridge

namespace Seed
open Support
variable {n : Nat} (b : Seed n)

def S₀ := Planes.wedge fixedE (36+360*b.u,0,-270+4500*b.u)
def R := b.rScale • fixedE
def D := b.dScale • Planes.wedge b.S₀ fixedE
def S := b.sScale • b.S₀
def κ := b.t*b.t*b.t
def η := b.κ*b.κ
def taper := b.η*b.csc

def mixer (j : ℚ) : Support :=
  (j • (b.cScale • fixedC.1) + (1-j) • base.1,(-b.η)*j*(1-j))

def gate : Support :=
  (b.cot • b.S - b.D - b.taper • b.R, -750*b.taper)

def jump (i : Fin n) : Support :=
  let z := b.item i
  (z.mass • (z.slope • b.R - b.D),z.mass*z.start*z.slope)

def strip : Nat → Support
  | 0 => (b.S,0)
  | k+1 => strip k + if h : k < n then b.jump ⟨k,h⟩ else 0

theorem next (i : Fin n) : b.strip (i.val+1) = b.strip i.val + b.jump i := by
  rw [strip,dite_eq_left i.isLt]

def guard : Support := b.strip n + (b.κ • b.R,b.κ*830)

def tipA := meet capSeat b.guard (b.probe,b.lower)
def tipC := meet capSeat fixedC (b.probe,b.upper)
def tipE := meet fixedC b.guard (b.R,b.axial)

def row : Trace.Flag → Support
  | .A => roof
  | .a => capSeat
  | .B => ((1,2,0),396)
  | .b => ((-25,-10,2),560)
  | .P => b.mixer b.pMix
  | .C => fixedC
  | .D => ((135,470,18),133200)
  | .d => ((-254475,-218750,26118),16732080)
  | .E => thinE b.η
  | .G => thinG b.η
  | .Z => ((2,0,-15),-1/1000)
  | .T => cap b.tipA b.tipC b.tipE
  | .R => b.mixer b.rMix
  | .V => b.gate
  | .Q => b.strip 0
  | .guard => b.guard

def half : Face n → Support
  | none => base
  | some (.inl h) => b.row h
  | some (.inr i) => b.strip (i.val+1)

def planes : Planes n := ⟨fun f => (b.half f).1,fun f => (b.half f).2⟩

theorem panel_row (k : Nat) (h : k ≤ n) :
    b.half (F k h) = b.strip k := by cases k <;> rfl

theorem guard_row : b.half Pattern.W = b.strip n + (b.κ • b.R,b.κ*830) := rfl

end Seed

end
end Bloom.Plan.EmitPlane
