import Blooming.EmitPlaneCap
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {m : ℕ}

theorem mix_eq {b : Seed m} {dr dd db : ℚ} {j : E} {q : ℚ}
    (p : read (bind b dr dd db) j = (q:ℝ)) :
    values (bind b dr dd db) (mixed j) = convert (b.mixer q) := by
  simp only [mixed,valuesSub,valuesAct,valuesAdd,C₀_eq,H₀_eq,valuesU,read_k,
    read_sub,read_mul,read_one,p]
  have l : bind b dr dd db .cs = b.cScale := rfl
  have t : bind b dr dd db .eta = b.η := rfl
  simp [convert,up,Support.fixedC,Support.base,Seed.mixer,real,l,t]

theorem e_eq (a : Input) (q : ℚ) (h : a .eta = q) :
    values a (table (some .E)) = convert (Support.thinE q) := by
  simp only [table,valuesAdd,valuesAct,A₀_eq,e,read_div,read_one,
    read_ofNat a 2,read_ofNat a 10000000,read_k,h,Support.thinE,convert_add,
    convert_scale,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one]
  rw [smul_smul]
  congr 2

theorem g_eq (a : Input) (q : ℚ) (h : a .eta = q) :
    values a (table (some .G)) = convert (Support.thinG q) := by
  simp only [table,valuesAdd,valuesSub,valuesAct,A₀_eq,C₀_eq,g,read_div,read_one,
    read_ofNat a 2,read_ofNat a 10000,read_ofNat a 4230,read_k,h,Support.thinG,convert_add,
    convert_sub,convert_scale,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  norm_num [values,tripleVal,real,convert,read_ofNat a 26]

theorem gate_eq (b : Seed m) (dr dd db : ℚ) :
    values (bind b dr dd db) (table (some .V)) = convert b.gate := by
  simp only [table,values,convert,Seed.gate,tripleSub,tripleScale,read_k,read_mul,read_neg,
    read_ofNat (bind b dr dd db) 750,realS,realD,realR,
    Angular.Fan.transport_smul,Angular.Fan.transport_sub,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat]
  rfl

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
