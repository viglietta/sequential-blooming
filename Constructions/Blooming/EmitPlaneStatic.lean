import Blooming.EmitPlaneXY
import Blooming.EmitPlaneSigns
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

structure Facts (a : Input) : Prop where
  box : Cert.Brackets zone a
  η : 0 < a .eta
  κ : 0 < a .kappa
  τ : 0 < a .taper
  p : 0 < a .p
  r : a .r < 1
  order : a .p < a .r
  frac : a .frac = a .taper / a .kappa
  coeff : a .alpha = read a alpha

theorem Facts.laws {a : Input} (h : Facts a) : Laws (scheme a) (actual a) := by
  refine ⟨h.κ,h.η,h.τ,h.p,h.r,h.order,?_,?_,axis_law h.box h.coeff,?_,?_,?_⟩
  all_goals simp [actual,scheme,table,W₀,mix,mixed,read_ofNat a 2]

open MeshCert (old nodeFace)
variable {n : ℕ} {p : Planes n} {a : Input}

def Realizes (a : Input) (p : Planes n) : Prop :=
  ∀ j, actual a j = (real (p.normal (nodeFace j n)),(p.offset (nodeFace j n):ℝ))

theorem incidence (n : ℕ) (i : Fin 29) :
    old n i = (nodeFace (triple i).1 n,nodeFace (triple i).2.1 n,nodeFace (triple i).2.2 n) := by
  fin_cases i <;> rfl

theorem labeled {u : Face n} (h : MeshCert.Named u) :
    ∃ j ∈ labels, u = nodeFace j n := by
  rcases u with _|(s|i)
  · exact ⟨none,List.mem_cons_self,rfl⟩
  · exact ⟨some s,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨flagId s,List.mem_finRange _,by rw [named_id]⟩),rfl⟩
  · contradiction

theorem Realizes.side (h : Realizes a p) (x y z w : Key) :
    (p.test (nodeFace x n,nodeFace y n,nodeFace z n) (nodeFace w n):ℝ) =
      d3 (actual a x) (actual a y) (actual a z) *
        d4 (actual a x) (actual a y) (actual a z) (actual a w) := by
  rw [h x,h y,h z,h w]
  simp [Planes.test,Planes.minor,Planes.det3,Planes.det4,Raw.qdot,Planes.wedge,d3,d4,
    real,dot,cross]

theorem kept_static (h : Facts a) (w : Realizes a p) : MeshCert.Static p := by
  intro i u e off
  obtain ⟨j,hj,rfl⟩ := labeled e
  have k := List.all_eq_true.mp (passing i) j hj
  rw [incidence] at off ⊢
  have out : j ∉ [(triple i).1,(triple i).2.1,(triple i).2.2] := by
    intro m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp [corners] at off
  simp only [pass,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,out,false_or] at k
  rw [← Rat.cast_pos (K:=ℝ),w.side]
  exact positive a h.box h.frac h.laws k.1 k.2

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
