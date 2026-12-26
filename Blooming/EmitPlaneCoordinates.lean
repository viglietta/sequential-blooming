import Blooming.EmitPlaneClear
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {n : ℕ}
def packet (b : Seed n) (dr dd db : ℚ) (y : ℝ) : Input
  | .u => b.u
  | .rs => b.rScale
  | .ds => b.dScale
  | .ss => b.sScale
  | .cs => b.cScale
  | .p => b.pMix
  | .r => b.rMix
  | .cot => b.cot
  | .eta => b.η
  | .kappa => b.κ
  | .taper => b.taper
  | .frac => (b.taper:ℝ)/b.κ
  | .alpha => y
  | .dr => dr
  | .dd => dd
  | .off => db
  | .px => b.probe.1
  | .py => b.probe.2.1
  | .pz => b.probe.2.2
  | .lower => b.lower
  | .upper => b.upper
  | .axial => b.axial

def bind (b : Seed n) (dr dd db : ℚ) :=
  packet b dr dd db (read (packet b dr dd db 0) alpha)

variable (b : Seed n) (dr dd db : ℚ)

def fulfills := b.guard = (b.S,0) +
  b.κ • (((1+dr) • b.R - dd • b.D,830+db) : Support)

def rowOf (b : Seed n) : Key → Support
  | none => Support.base
  | some j => b.row j

def convert (x : Support) : Form := (real x.1,x.2)

@[simp] theorem convert_scale (r : ℚ) (x : Support) :
    convert (r • x) = (r:ℝ) • convert x := by
  simp [convert,real]
@[simp] theorem convert_add (x y : Support) :
    convert (x+y) = convert x + convert y := by simp [convert,real]
@[simp] theorem convert_sub (x y : Support) :
    convert (x-y) = convert x - convert y := by simp [convert,real]

theorem sbase_eq :
    tripleVal (bind b dr dd db) Sbase = real b.S₀ := by
  norm_num [Sbase,R₀,tripleVal,read_ofNat (bind b dr dd db) 162,read_ofNat (bind b dr dd db) 81,read_ofNat (bind b dr dd db) 900,
    read_ofNat (bind b dr dd db) 36,read_ofNat (bind b dr dd db) 360,read_ofNat (bind b dr dd db) 270,read_ofNat (bind b dr dd db) 4500,
    Cert.V.cross,Seed.S₀,EmitPlane.Support.fixedE,Planes.wedge,real]
  exact ⟨rfl,rfl,rfl⟩

theorem realR : tripleVal (bind b dr dd db) R = real b.R := by
  rw [R,tripleScale,read_k,Seed.R,Angular.Fan.transport_smul]
  have t : tripleVal (bind b dr dd db) R₀ = real Support.fixedE := by
    norm_num [tripleVal,R₀,Support.fixedE,real,read_ofNat (bind b dr dd db) 162,read_ofNat (bind b dr dd db) 81,read_ofNat (bind b dr dd db) 900]
  rw [t]; rfl

theorem realS : tripleVal (bind b dr dd db) S = real b.S := by
  rw [S,tripleScale,read_k,sbase_eq,Seed.S,Angular.Fan.transport_smul]
  rfl

theorem wedge_cast (x y : PointQ) : real (Planes.wedge x y) = cross (real x) (real y) := by
  simp [real,Planes.wedge,cross]

theorem realD : tripleVal (bind b dr dd db) D = real b.D := by
  rw [D,tripleScale,read_k,tripleCross,sbase_eq,Seed.D,Angular.Fan.transport_smul,wedge_cast]
  have t : tripleVal (bind b dr dd db) R₀ = real Support.fixedE := by
    norm_num [tripleVal,R₀,Support.fixedE,real,read_ofNat (bind b dr dd db) 162,read_ofNat (bind b dr dd db) 81,read_ofNat (bind b dr dd db) 900]
  rw [t]; rfl

theorem realW (w : fulfills b dr dd db) :
    values (bind b dr dd db) W₀ = convert b.guard := by
  rw [w,W₀,valuesAdd,valuesAct,read_k,convert_add,convert_scale]
  have q : values (bind b dr dd db) jump = convert (((1+dr) • b.R - dd • b.D,830+db) : Support) := by
    simp only [jump,values,tripleSub,tripleScale,realR,realD,read_add,
      read_one,read_k,read_ofNat (bind b dr dd db) 830,convert,Angular.Fan.transport_sub,Angular.Fan.transport_smul,
      Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
    rfl
  rw [q]
  simp only [values,realS,convert,read_zero,Rat.cast_zero]
  rfl

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
