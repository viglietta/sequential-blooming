import Blooming.EmitPlaneCoordinates
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {m : ℕ} {a : Input}

theorem meet {u v w : Row} {x y z : Support}
    (e : values a u = convert x) (f : values a v = convert y) (g : values a w = convert z) :
    tripleVal a (intersection u v w) = real (Support.meet x y z) := by
  obtain ⟨u₀,u₁⟩ := Prod.mk.inj e
  obtain ⟨v₀,v₁⟩ := Prod.mk.inj f
  obtain ⟨w₀,w₁⟩ := Prod.mk.inj g
  simp only [intersection,Support.meet,Angular.Fan.transport_smul,Angular.Fan.transport_add,
    wedge_cast,Raw.cast_dot,tripleScale,tripleAdd,read_div,read_one,one_div,
    tripleDot,tripleCross,Rat.cast_inv,u₀,u₁,v₀,v₁,w₀,w₁]

theorem cap_eq {u v w : V3} {x y z : PointQ}
    (e : tripleVal a u = real x) (f : tripleVal a v = real y) (g : tripleVal a w = real z) :
    values a (cap u v w) = convert (Support.cap x y z) := by
  simp only [values,cap,convert,Support.cap,Angular.Fan.transport_smul,Angular.Fan.transport_sub,
    wedge_cast,Raw.cast_dot,tripleScale,tripleSub,tripleDot,tripleCross,Rat.cast_mul,read_mul,
    e,f,g]

theorem C₀_eq (a : Input) : values a C₀ = convert Support.fixedC := by
  norm_num [values,C₀,tripleVal,convert,Support.fixedC,real,
    read_ofNat a 1215,read_ofNat a 4230,read_ofNat a 162]

theorem a₀_eq (a : Input) : values a a₀ = convert Support.capSeat := by
  norm_num [values,a₀,tripleVal,convert,Support.capSeat,real,
    read_ofNat a 25,read_ofNat a 10,read_ofNat a 2,read_ofNat a 1440]

theorem H₀_eq (a : Input) : values a H₀ = convert Support.base := by
  norm_num [values,H₀,tripleVal,convert,Support.base,real]

theorem A₀_eq (a : Input) : values a A₀ = convert Support.roof := by
  norm_num [values,A₀,tripleVal,convert,Support.roof,real,read_ofNat a 2,read_ofNat a 4]

theorem lid_eq {b : Seed m} {dr dd db : ℚ} (w : fulfills b dr dd db) :
    values (bind b dr dd db) lid = convert (Support.cap b.tipA b.tipC b.tipE) := by
  apply cap_eq
  · exact meet (a₀_eq _) (realW b dr dd db w) rfl
  · exact meet (a₀_eq _) (C₀_eq _) rfl
  exact meet (C₀_eq _) (realW b dr dd db w) (Prod.ext (realR b dr dd db) rfl)

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
