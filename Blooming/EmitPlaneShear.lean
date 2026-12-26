import Blooming.EmitPlaneAllows
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {d : Data} {s : Table} (b : Laws d s)
include b

theorem shear3 {x y z : Key} (h : [x,y,z].Nodup) :
    Same (d3 (s x) (s y) (s z))
      (d3 (normal d s [x,y,z] x) (normal d s [x,y,z] y) (normal d s [x,y,z] z)) := by
  rw [← done]
  apply then_same (minor3 h (one b _))
  apply then_same (minor3 h (two b _))
  apply then_same (minor3 h (three b _))
  apply then_same (minor3 h (four b _))
  apply then_same (minor3 h (five b _))
  exact minor3 h (six b _)

theorem shear4 {x y z t : Key} (h : [x,y,z,t].Nodup) :
    Same (d4 (s x) (s y) (s z) (s t))
      (d4 (normal d s [x,y,z,t] x) (normal d s [x,y,z,t] y) (normal d s [x,y,z,t] z) (normal d s [x,y,z,t] t)) := by
  rw [← done]
  apply then_same (minor4 h (one b _))
  apply then_same (minor4 h (two b _))
  apply then_same (minor4 h (three b _))
  apply then_same (minor4 h (four b _))
  apply then_same (minor4 h (five b _))
  exact minor4 h (six b _)

theorem test {x y z t : Key} (h : [x,y,z,t].Nodup) (e :
    0 < d3 (normal d s [x,y,z] x) (normal d s [x,y,z] y) (normal d s [x,y,z] z) *
      d4 (normal d s [x,y,z,t] x) (normal d s [x,y,z,t] y)
        (normal d s [x,y,z,t] z) (normal d s [x,y,z,t] t)) :
    0 < d3 (s x) (s y) (s z) * d4 (s x) (s y) (s z) (s t) := by
  obtain ⟨u,a,k⟩ := shear3 b (show [x,y,z].Nodup by simp at h ⊢; tauto)
  obtain ⟨v,c,m⟩ := shear4 b h
  rw [k,m,mul_mul_mul_comm]
  exact mul_pos (mul_pos a c) e

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
