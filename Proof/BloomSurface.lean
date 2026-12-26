import Blooming.SearchInput
import Blooming.Compose
import Blooming.EmitPlaneField

namespace Bloom.Checking
open Spatial Search Binary

def Admissible {n : Nat} (p : Packet n) (vs : List Target.PointQ) :=
  ∃ d : Solid n, Represents p d ∧ d.Input ∧ ∀ x, x ∈ vs.map Target.real ↔ d.vertex x

structure Scheme (n : Nat) where
  packet : Packet n
  vertices : List Target.PointQ

variable {n : Nat}

def Scheme.word (a : Scheme n) := Target.code a.packet a.vertices
def Scheme.planes (a : Scheme n) := (extract a.packet).planes
def Scheme.pin (a : Scheme n) (i : Fin n) := (extract a.packet).joints i |>.2

namespace Geometry
noncomputable section

def toV (t : Tuple) : V := (t 0,t 1,t 2)

def vertexAt (a : Scheme n) (i : Nat) : V :=
  Target.real (a.vertices.getD i (0,0,0))

def coord (k : Fin 3) (p : V) : ℝ :=
  if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2

def gap (a : Scheme n) (f : Fin (n+1)) (p : V) : ℝ :=
  (a.planes f).2 - dot (toV (a.planes f).1) p

def inside (a : Scheme n) (p : V) := ∀ f, 0 ≤ gap a f p

def keeps (a : Scheme n) (p q : V) := ∀ f, gap a f p = 0 → gap a f q = 0

abbrev Index (a : Scheme n) := Fin a.vertices.length

def atV (a : Scheme n) (i : Index a) := vertexAt a i.val

def shared (a : Scheme n) (f g : Fin (n+1)) (i : Index a) :=
  gap a f (atV a i) = 0 ∧ gap a g (atV a i) = 0

structure Valid (a : Scheme n) : Prop where
  volume : ∃ p, ∀ f, 0 < gap a f p
  facets : ∀ f, ∃ p, gap a f p = 0 ∧ ∀ g, g ≠ f → 0 < gap a g p
  contained : ∀ i, inside a (atV a i)
  extreme : ∀ i p, inside a p → keeps a (atV a i) p → atV a i = p
  high : ∀ p, inside a p → ∀ k, ∃ i, keeps a p (atV a i) ∧ coord k p ≤ coord k (atV a i)
  low : ∀ p, inside a p → ∀ k, ∃ i, keeps a p (atV a i) ∧ coord k (atV a i) ≤ coord k p
  hinges : ∀ i : Fin n, inside a (toV (a.pin i)) ∧
    gap a i.succ (toV (a.pin i)) = 0 ∧ gap a (a.packet.tree.parent i) (toV (a.pin i)) = 0 ∧
    ∃ j : Index a, atV a j ≠ toV (a.pin i) ∧ shared a i.succ (a.packet.tree.parent i) j

end
end Geometry
end Bloom.Checking
