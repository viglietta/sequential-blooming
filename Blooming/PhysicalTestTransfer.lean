import Blooming.PhysicalTestStable
import Blooming.PhysicalTestContract

namespace Bloom.PhysicalTest
noncomputable section
open Spatial

abbrev Point := Cert.Ref.Param → ℝ

def testRow (v : Point) (r : Cert.Ref.Test) := Cert.Expr.row Cert.realRoot v r.pose

def window (v : Point) (b : Cert.Ref.Barrier) := Cert.Expr.window Cert.realRoot v b.pose

def footprint (v : Point) (τ : ℝ) :=
  (Cert.Ref.tests.map fun r => patch (testRow v r) τ) ++
    (Cert.Ref.barriers.map fun b => patch (window v b).row τ)

def Radius (v : Point) (τ ε : ℝ) : Prop :=
  ∀ r ∈ footprint v τ, ∀ p : Cert.Row ℝ, Near ε p r → p.Transverse

variable {v : Point} {τ ε : ℝ}

theorem transfer (box : Cert.Brackets Cert.Ref.bounds v) (l : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ Radius v τ ε := by
  refine uniform (footprint v τ)
    (P:=fun r e => ∀ p : Cert.Row ℝ, Near e p r → p.Transverse)
    (fun _ _ _ m f p hp => f p (Near.mono m hp)) ?_
  intro r m
  rcases List.mem_append.mp m with a|a
  · obtain ⟨q,h,rfl⟩ := List.mem_map.mp a
    exact stable (shrink (Cert.Ref.order Cert.realRoot box q h).2 l)
  · obtain ⟨b,h,rfl⟩ := List.mem_map.mp a
    exact stable (shrink (Cert.Ref.barrier Cert.realRoot box b h).2.1 l)

variable {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}

def Witness (d : Solid n) (x : Pose n) (i : Fin n) (ε : ℝ) (r : Cert.Row ℝ) : Prop :=
  ∃ (w : Time) (a b : Fin (n+1)) (p : Cert.Row ℝ),
    Placed d (time.sweep x i w) a b p ∧ Near ε p r

theorem Radius.blocks (h : Radius v τ ε) (input : d.Input)
    {r : Cert.Row ℝ} (m : r ∈ footprint v τ) (g : Witness d x i ε r) :
    ¬ d.motion.Weak x i := by
  obtain ⟨w,a,b,p,row,q⟩ := g
  exact fun safe => collision input row (h _ m _ q) (safe w)

theorem Radius.order (h : Radius v τ ε) (input : d.Input)
    {r : Cert.Ref.Test} (m : r ∈ Cert.Ref.tests)
    (g : Witness d x i ε (patch (testRow v r) τ)) : ¬ d.motion.Weak x i :=
  h.blocks input (List.mem_append_left _ (List.mem_map.mpr ⟨r,m,rfl⟩)) g

theorem Radius.triangle (h : Radius v τ ε) (input : d.Input)
    {b : Cert.Ref.Barrier} (m : b ∈ Cert.Ref.barriers)
    (g : Witness d x i ε (patch (window v b).row τ)) : ¬ d.motion.Weak x i :=
  h.blocks input (List.mem_append_right _ (List.mem_map.mpr ⟨b,m,rfl⟩)) g

end
end Bloom.PhysicalTest
