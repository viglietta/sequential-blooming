import Blooming.RealizeNominal

namespace Bloom.Realize
noncomputable section
open Cert.Ref
open PhysicalTest (tower Point)
open Trace (Flag)

def spine := unit (old 6-O)
def reachH := O + Cert.V.scale (830 / Cert.V.dot spine (node 4-O)) (node 4-O)

def corner : Nat → Pt
  | 26 => O + Cert.V.scale 750 spine
  | 27 => node 15
  | 28 => reachH
  | 29 => O + Cert.V.scale 830 spine
  | j => node j

def branch (k : Fin 5) : Flag := if k = 0 then .Q else .guard

def left (k : Fin 5) : Nat := if k = 0 then 26 else 6
def right (k : Fin 5) : Nat := if k = 0 then 28 else 4
def upper (k : Fin 5) : Nat := if k = 0 then 14 else 28
def lower (k : Fin 5) : Nat := if k = 0 then 27 else 29

def patchIds (k : Fin 5) := [left k,right k,upper k,lower k]
def cornerAt (k : Fin 5) (j : Nat) :=
  (path .c).foldl (event (tower k).setting) (corner j)
def splitPose (k : Fin 5) : Cert.Row X :=
  let r := tower k
  let f := place r.setting r.src
  let p := cornerAt k
  ⟨f r.j,f r.i,p (left k),p (right k),p (upper k),[p (lower k)]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem checkedCuts : ∀ k : Fin 5, Cert.Expr.crosses bounds (splitPose k) = true :=
  by decide +kernel

theorem cut {v : Point} (box : Cert.Brackets bounds v) (k : Fin 5) :
    (Cert.Expr.row Cert.realRoot v (splitPose k)).Transverse :=
  Cert.Expr.crossing Cert.realRoot box (checkedCuts k)

end
end Bloom.Realize
