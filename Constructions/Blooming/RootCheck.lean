import Blooming.Divided

namespace Bloom.Cert.Ref.Tangent
open V

def E0 : Pt := ⟨162,81,900⟩
def D4 : Pt := ⟨36+360*u,0,-270+4500*u⟩
def Y : Pt := ⟨0,1,0⟩
def L := cross Y F
def edge := unit E0
def N := unit (cross F edge)
def dir := cross N edge
def tip := axis F y (scale (dot edge D4) edge +
  scale (norm (cross edge D4)) (axis edge (-h) dir))
def normal := axis F y (axis edge (-h) N)
def trim (p : Pt) : Pt := E0 - scale (dot normal E0/dot normal (p-E0)) (p-E0)
def baseB : Pt := ⟨396,0,4230⟩
def normalB := unit ⟨1,2,0⟩
def axisB := unit (cross normalB (scale (-1) Y))
def halfB := norm (cross normalB Y) / (1-dot normalB Y)
def endpoint := baseB + axis axisB halfB (⟨196,100,1230⟩ - baseB)
def m := dot L (baseB-endpoint) / dot F (baseB-endpoint)
def q := dot Y tip
def g := dot L tip - m*dot F tip - (dot L baseB - m*dot F baseB)
def deriv := dot (cross F normal) (trim D4)
def weights : Param → Int × Int × Int
  | .u => (298377409,817199139,919408582)
  | .y => (658833103,33009400,223044194)
  | .h => (1428618714,70569685,4402090324)
def err (i : Param) : X :=
  let a := weights i
  (Expr.integer a.1*q + Expr.integer a.2.1*g + Expr.integer a.2.2*deriv)/1000000000000
def improve (i : Param) : X := Expr.input i - err i

def mid (i : Param) : Box := const (centerTick i * 10^18)
def narrow (p : Fixed) (r : Int) : Bool :=
  p.ok && decide (-r ≤ p.val.lo ∧ p.val.hi ≤ r)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem center_check (i : Param) :
    narrow (Expr.box mid (err i)) (10^21) = true := by cases i <;> decide +kernel
theorem secant_check (i j : Param) :
    narrow (Expr.slope bounds i (improve j)) (10^49) = true := by
  cases i <;> cases j <;> decide +kernel

end Bloom.Cert.Ref.Tangent
