import Blooming.EmitPlaneShear

namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Cert (Expr Box)
open Cert.V (scale)

inductive Code where
  | u | rs | ds | ss | cs | p | r | cot | eta | kappa | taper | frac
  | alpha | dr | dd | off | px | py | pz | lower | upper | axial
  deriving DecidableEq, Repr

def between (a b : Int) (e : Nat) : Box := ⟨a*10^e,b*10^e⟩
def zone : Code → Box
  | .u => between 636457103923572 636457103923574 35
  | .rs => between 108927227126915139 108927227126915141 30
  | .ds => between 391029236592 391029236595 30
  | .ss => between 358982090068288 358982090068291 30
  | .cs => between 22706540775470422 22706540775470425 30
  | .p | .r => between 8158258 8158260 43
  | .cot => between 7873473 7873477 43
  | .alpha => between 2283 2285 47
  | .px => between 94559290919008 94559290919010 36
  | .py => between 26210190274195 26210190274197 36
  | .pz => between (-19276058380405) (-19276058380403) 36
  | .axial => between 90228048719581 90228048719585 39
  | _ => between (-1) 1 25

abbrev E := Expr Code
abbrev V3 := Cert.V E
abbrev Row := V3 × E
abbrev k : Code → E := Expr.input
def H₀ : Row := (⟨0,-1,0⟩,0)
def C₀ : Row := (⟨-1215,4230,-162⟩,0)
def A₀ : Row := (⟨-1,2,0⟩,4)
def a₀ : Row := (⟨25,-10,-2⟩,1440)
def R₀ : V3 := ⟨162,81,900⟩
def Sbase := Cert.V.cross R₀ ⟨36+360*k .u,0,-270+4500*k .u⟩
def R := Cert.V.scale (k .rs) R₀
def D := Cert.V.scale (k .ds) (Cert.V.cross Sbase R₀)
def S := Cert.V.scale (k .ss) Sbase
def act (a : E) (y : Row) : Row := (Cert.V.scale a y.1,a*y.2)
def e : Row := act (1/10000000) (⟨15,0,-1⟩,710)
def g : Row := act (1/4230) C₀ - act (1/2) A₀ + act (1/10000) (⟨1,0,0⟩,26)
def U : Row := (⟨0,0,0⟩,1)
def pole : Row := (Cert.V.scale (-1) R,-750)
def jump : Row := (Cert.V.scale (1+k .dr) R - Cert.V.scale (k .dd) D,830+k .off)
def W₀ : Row := (S,0) + act (k .kappa) jump
def n : V3 := ⟨k .px,k .py,k .pz⟩
def intersection (a b c : Row) :=
  Cert.V.scale (1/Cert.V.dot a.1 (Cert.V.cross b.1 c.1))
    (Cert.V.scale a.2 (Cert.V.cross b.1 c.1) + Cert.V.scale b.2 (Cert.V.cross c.1 a.1) +
      Cert.V.scale c.2 (Cert.V.cross a.1 b.1))
def cap (x y z : V3) : Row :=
  let b := Cert.V.cross (y-x) (z-x)
  let d := Cert.V.dot b x
  (Cert.V.scale d b,d*d)
def lid := cap (intersection a₀ W₀ (n,k .lower)) (intersection a₀ C₀ (n,k .upper))
  (intersection C₀ W₀ (R,k .axial))

def mixed (j : E) := act j (act (k .cs) C₀) + act (1-j) H₀ - act (k .eta*j*(1-j)) U
def table : Key → Row
  | none => H₀
  | some .A => A₀
  | some .a => a₀
  | some .B => (⟨1,2,0⟩,396)
  | some .b => (⟨-25,-10,2⟩,560)
  | some .P => mixed (k .p)
  | some .C => C₀
  | some .D => (⟨135,470,18⟩,133200)
  | some .d => (⟨-254475,-218750,26118⟩,16732080)
  | some .E => act (1/2) A₀ + act (k .eta) e
  | some .G => act (1/2) A₀ + act (k .eta) g
  | some .Z => (⟨2,0,-15⟩,-1/1000)
  | some .T => lid
  | some .R => mixed (k .r)
  | some .V => (Cert.V.scale (k .cot) S - D - Cert.V.scale (k .taper) R,-750*k .taper)
  | some .Q => (S,0)
  | some .guard => W₀

def changeTo : Move → Row
  | .plus => U
  | .minus => act (-1) U
  | .pH => act (k .cs) C₀ - act (k .eta*(1-k .p)) U
  | .pC => H₀ - act (k .eta*k .p) U
  | .rH => act (k .cs) C₀ - act (k .eta*(1-k .r)) U
  | .rC => H₀ - act (k .eta*k .r) U
  | .rP => act (k .cs) C₀ - H₀ + act (k .eta*(k .r+k .p-1)) U
  | .e => e
  | .g => g
  | .ge => g - e
  | .qw => jump
  | .iq => pole
  | .iw => act (k .frac) pole - act (k .alpha) jump

def pivot (L : List Key) (j : Key) : Row :=
  match pick L j with
  | none => table j
  | some f => changeTo f

def minor (x y z : Row) := Cert.V.dot x.1 (Cert.V.cross y.1 z.1)
def full (x y z w : Row) :=
  -x.2*minor y z w + y.2*minor x z w - z.2*minor x y w + w.2*minor x y z

def check (x y z w : Key) : Bool :=
  let a := pivot [x,y,z]
  let b := pivot [x,y,z,w]
  Expr.positive zone (minor (a x) (a y) (a z) * full (b x) (b y) (b z) (b w))

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
