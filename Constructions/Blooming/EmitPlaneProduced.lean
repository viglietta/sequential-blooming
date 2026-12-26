import Blooming.EmitPlaneNamed
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {m : ℕ} {b : Seed m} {dr dd db : ℚ}

theorem produced (w : fulfills b dr dd db) : Realizes (bind b dr dd db) b.planes := by
  intro j
  have k₀ : (real (b.planes.normal (MeshCert.nodeFace j m)),(b.planes.offset (MeshCert.nodeFace j m):ℝ)) =
      convert (rowOf b j) := by cases j <;> rfl
  rw [k₀]
  unfold actual
  rcases j with _|j
  · exact H₀_eq _
  cases j with
  | C => exact C₀_eq _
  | A => exact A₀_eq _
  | a => exact a₀_eq _
  | guard => exact realW _ _ _ _ w
  | V => exact gate_eq ..
  | T => exact lid_eq w
  | E => exact e_eq _ _ rfl
  | G => exact g_eq _ _ rfl
  | P => exact mix_eq (b:=b) (j:=k .p) (q:=b.pMix) rfl
  | R => exact mix_eq (b:=b) (j:=k .r) (q:=b.rMix) rfl
  | Q => exact Prod.ext (realS ..) (by simp [values,convert,table,rowOf,Seed.row,Seed.strip])
  | B =>
    norm_num [values,convert,table,tripleVal,rowOf,Seed.row,real,
      read_ofNat (bind b dr dd db) 2,
      read_ofNat (bind b dr dd db) 396]
  | b =>
    norm_num [values,convert,table,tripleVal,rowOf,Seed.row,real,
      read_ofNat (bind b dr dd db) 25,
      read_ofNat (bind b dr dd db) 10,
      read_ofNat (bind b dr dd db) 2,
      read_ofNat (bind b dr dd db) 560]
  | D =>
    norm_num [values,convert,table,tripleVal,rowOf,Seed.row,real,
      read_ofNat (bind b dr dd db) 135,
      read_ofNat (bind b dr dd db) 470,
      read_ofNat (bind b dr dd db) 18,
      read_ofNat (bind b dr dd db) 133200]
  | d =>
    norm_num [values,convert,table,tripleVal,rowOf,Seed.row,real,
      read_ofNat (bind b dr dd db) 254475,
      read_ofNat (bind b dr dd db) 218750,
      read_ofNat (bind b dr dd db) 26118,
      read_ofNat (bind b dr dd db) 16732080]
  | Z =>
    norm_num [values,convert,table,tripleVal,rowOf,Seed.row,real,
      read_ofNat (bind b dr dd db) 2,
      read_ofNat (bind b dr dd db) 15,
      read_ofNat (bind b dr dd db) 1000]

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
