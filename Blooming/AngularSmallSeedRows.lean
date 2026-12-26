import Blooming.AngularSmallBound
import Blooming.EmitPlaneSeed

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

theorem transport_add (x y : PointQ) : real (x+y) = real x + real y := by
  ext <;> simp [real]

theorem transport_sub (x y : PointQ) : real (x-y) = real x - real y := by
  ext <;> simp [real]

theorem transport_smul (t : ℚ) (x : PointQ) : real (t • x) = (t:ℝ) • real x := by
  ext <;> simp [real]

theorem transport_k (b : Seed n) : (b.κ:ℝ) = Scale.kappa b.t := by
  simp [Seed.κ,Scale.kappa]
  ring

structure Fit (b : Seed n) (a : Axes) (f : Mesh.Frame n) : Prop where
  radial : real b.R = a.R
  depth : real b.D = a.D
  base : real b.S = a.S
  mass : ∀ i, ((b.item i).mass:ℝ) = f.β i
  slope : ∀ i, ((b.item i).slope:ℝ) = f.slope i
  start : ∀ i, ((b.item i).start:ℝ) = f.start i

theorem Fit.jump (e : Fit b a f) (i : Fin n) :
    real (b.jump i).1 = Fan.jump a f i ∧
      ((b.jump i).2:ℝ) = f.β i * (f.slope i * f.start i) := by
  simp only [Seed.jump,Fan.jump,transport_smul,transport_sub,e.radial,e.depth,e.mass,
    e.slope,e.start,Rat.cast_mul]
  exact ⟨trivial,by ring⟩

theorem Fit.normal (e : Fit b a f) (k : Nat) (h : k ≤ n) :
    real (b.strip k).1 = Fan.normal a f k ∧
      ((b.strip k).2:ℝ) = constant f k := by
  induction k with
  | zero => exact ⟨e.base,by simp [Seed.strip,constant,Mesh.sumTo]⟩
  | succ j ih =>
    let i : Fin n := ⟨j,h⟩
    have x := ih (Nat.le_of_succ_le h)
    rw [b.next i,Fan.next a f i,constant,Mesh.sumTo,dite_eq_left i.isLt]
    simp only [Prod.fst_add,Prod.snd_add,Rat.cast_add,transport_add,(e.jump i).1,(e.jump i).2]
    exact ⟨congrArg (· + Fan.jump a f i) x.1,congrArg (· + f.β i*(f.slope i*f.start i)) x.2⟩

theorem Fit.panel (e : Fit b a f) (k : Nat) (h : k ≤ n) :
    Fan.Support b.planes.raw (F k h) (Fan.normal a f k) (constant f k) := by
  refine ⟨1,by norm_num,?_⟩
  simp only [Planes.raw,Seed.planes,b.panel_row k h,one_smul,one_mul]
  exact e.normal k h

theorem Fit.guard (e : Fit b a f) :
    Fan.Support b.planes.raw Pattern.W (endNormal a f (Scale.kappa b.t))
      (constant f n + Scale.kappa b.t * 830) := by
  refine ⟨1,by norm_num,?_⟩
  simp only [Planes.raw,Seed.planes,b.guard_row,one_smul,one_mul,Prod.fst_add,
    Prod.snd_add,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,transport_add,transport_smul,
    (e.normal n le_rfl).1,(e.normal n le_rfl).2,transport_k,e.radial,endNormal]
  exact ⟨trivial,trivial⟩

theorem Fit.strip (e : Fit b a f) :
    Matches a b.planes.raw f (Scale.kappa b.t) :=
  ⟨fun k h => (e.panel k h).copies,e.guard.copies⟩

end
end Bloom.Angular.Fan
