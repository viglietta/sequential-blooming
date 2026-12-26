import Blooming.EmitPlaneFresh
import Blooming.EmitPlaneStatic
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open MeshCert (nodeFace outerList)
open Angular.Fan (Axes)
variable {n : ℕ} {p : Planes n} {a : Input}
theorem clear {A : Axes} (r0 : A.R = tripleVal a R) (d0 : A.D = tripleVal a D)
    (s0 : A.S = tripleVal a S) (h : Facts a) (w : Realizes a p) : MeshCert.Fresh A p := by
  intro u hu nu r hr d hd t ht
  obtain ⟨q,hq,rfl⟩ := MeshCert.covered hu nu
  obtain ⟨i,rfl⟩ : ∃ i, r = read a (radial i) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨true,by norm_num [radial,read_ofNat a 788]⟩
    · exact ⟨false,by norm_num [radial,read_ofNat a 831]⟩
  obtain ⟨j,rfl⟩ : ∃ j, d = read a (depth j) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact ⟨true,by simp [depth]⟩
    · exact ⟨false,by norm_num [depth,read_ofNat a 8]⟩
  obtain ⟨l,rfl⟩ : ∃ l, t = read a (width l) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact ⟨true,by norm_num [width,read_ofNat a 9,read_ofNat a 4096]⟩
    · exact ⟨false,by simp [width]⟩
  have r := Cert.Expr.pos Cert.realRoot h.box (List.all_eq_true.mp (clear_ok i j l) q hq)
  change 0 < (actual a q).2 - dot (actual a q).1 (tripleVal a (lift i j l)) at r
  rw [w q,lift,tripleScale,read_div,read_one,one_div] at r
  simp only [MeshCert.gap,MeshCert.lift,MeshCert.det,r0,d0,s0]
  exact r

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
