import Blooming.Root

namespace Bloom.Cert.Ref.Axes
open Tangent V
inductive Group where
  | Y | selector | aux | X
  deriving DecidableEq
inductive Slot where
  | px | py | rx | ry | tx | ty | a | b | c
  deriving DecidableEq

def probes : Slot → Ref.X
  | .px => dot (trim D4) (axis F y edge)
  | .py => dot (trim D4) (axis F y (axis edge (-h) dir))
  | .rx => dot (trim ⟨176,90,1030⟩) (axis F y edge)
  | .ry => dot (trim ⟨176,90,1030⟩) (axis F y (axis edge (-h) dir))
  | .tx => dot tip (axis F y edge)
  | .ty => dot tip (axis F y (axis edge (-h) dir))
  | _ => 0

def tick : Slot → Int
  | .px => 923956092938
  | .py => 24059082313
  | .rx => 930617602216
  | .ry => 23600213308
  | .tx => 2589855330733
  | .ty => 303433597777
  | _ => 0

def base10 (g : Group) (s : Slot) : Int := match g,s with
  | .X,.a => 8
  | .Y,.b => -1
  | .X,.b => 1
  | _,.b => 0
  | .selector,.c | .X,.c => 12
  | _,_ => 10

def perturb (s : Slot) : Bool := match s with
  | .a | .b | .c => true
  | _ => false

def near (s : Slot) : Box := ⟨(tick s-1)*10^41,(tick s+1)*10^41⟩
def domain (g : Group) (s : Slot) : Box :=
  if perturb s then ⟨base10 g s*10^49-10^46,base10 g s*10^49+10^46⟩ else near s

abbrev Form := Expr Slot
open Expr
def det : Form := (input .rx-input .px)*(input .ty-input .py) -
  (input .ry-input .py)*(input .tx-input .px)
def A : Form := ((input .b-input .a)*(input .ty-input .py)-
    (input .ry-input .py)*(input .c-input .a))/det
def B : Form := ((input .rx-input .px)*(input .c-input .a)-
    (input .b-input .a)*(input .tx-input .px))/det
def C : Form := input .a - input .px*A - input .py*B
def line (r : Int) := -(integer r*A+C)/B
def site (z : Bool) : Int := if z then 832 else 788
def level (g : Group) (z : Bool) : Int := match g,z with
  | .Y,false => -174
  | .Y,true => 7205
  | .selector,false => -290
  | .selector,true => 7080
  | .aux,false => -317
  | .aux,true => 7062
  | .X,false => -465
  | .X,true => 6890

def subbox (v : Fixed) (b : Box) : Bool :=
  v.ok && decide (b.lo ≤ v.val.lo ∧ v.val.hi ≤ b.hi)
def range (v : Fixed) (l u : Int) : Bool :=
  v.ok && decide (l * 10^47 < v.val.lo ∧ v.val.hi < u * 10^47)

def valid (g : Group) := let b := box (domain g)
  range (b det) 2625000 2626000 && range (b A) (-120) (-70) &&
  range (b B) 440 700 && range (b C) 58000 93000 &&
  range (b (-A/B)) 167 168 && range (b (-C/A)) 788000 792000
def sensitivity (g : Group) (z : Bool) := let d := line (site z)
  range (slope (domain g) .a d) (-400) 400 &&
  range (slope (domain g) .b d) (-3000) (-1000) &&
  range (slope (domain g) .c d) (-400) 400
def fixed (g : Group) (s : Slot) :=
  if perturb s then const (base10 g s * 10^49) else near s

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
theorem probes_check (i : Slot) : subbox (box bounds (probes i)) (near i) = true := by
  cases i <;> decide +kernel

theorem valid_check (g : Group) : valid g = true := by cases g <;> decide +kernel
theorem sensitivity_check (g : Group) (z : Bool) : sensitivity g z = true := by
  cases z <;> cases g <;> decide +kernel

theorem level_check (g : Group) (z : Bool) :
    range (box (fixed g) (line (site z))) (level g z-1) (level g z+1) = true := by
  cases z <;> cases g <;> decide +kernel
end Bloom.Cert.Ref.Axes
