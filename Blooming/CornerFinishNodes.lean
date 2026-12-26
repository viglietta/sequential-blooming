import Blooming.CornerLegacy

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past
open Cert.Ref (plane)
set_option maxHeartbeats 800000

theorem divided25 (x : Sample) :
    dot (Front x) (x.ptAt 25) =
      -(x.seed.η:ℝ)*(1-(x.seed.pMix:ℝ))*(1-(x.seed.rMix:ℝ)) := by
  have a : Uses 25 (some .P) := by intro; simp [nodeFace,core,Pattern.fixed,corners,Pattern.label]
  have b : Uses 25 (some .R) := by intro; simp [nodeFace,core,Pattern.fixed,corners,Pattern.label]
  have h := hits (.inl rfl) a x
  have t := hits (.inr rfl) b x
  simp only [sumAt,blendAt,ite_true,show (Flag.R = .P) = False by decide,ite_false] at h t
  rw [dot_swap,dot_plus,dot_right,dot_right,dot_swap _ (Front x)] at h t
  exact part (distinct x) h t

theorem Limits.C25 (s : Limits ℱ X v) : Carries ℱ X v 25 (plane .C) := by
  obtain ⟨j,_,_,_,p,r⟩ := s.blend
  have g := (s.eta.neg.mul (p.const_sub 1)).mul (r.const_sub 1)
  rw [neg_zero,zero_mul,zero_mul] at g
  exact toUnit ⟨_,s.front,g.congr' (Eventually.of_forall fun i => (divided25 (X i)).symm)⟩
    (mapped v).2.2.2

theorem Limits.extra25 (s : Limits ℱ X v) (box : Cert.Brackets bounds v) :
    Tendsto (fun i => (X i).ptAt 25) ℱ (𝓝 (relative v 16)) := by
  have g : Generated ℱ X v 25 16 := by
    refine ⟨s.C25,s.P (j:=.R) (.inr rfl) ?_,carriesZ ?_⟩ <;>
      intro <;> simp [nodeFace,core,Pattern.fixed,corners,Pattern.label]
  exact Generated.result (k:=25) box (j:=16) (by decide) (lies box 16) g

end Past

namespace Finish

abbrev N (x : Sample) := Logic.N (register x.input)
abbrev body (x : Sample) := x.valid.signs.body
abbrev F (X : α → Sample) := fun i => (X i).specimen

variable {x : Sample}

def model : Nat → Cert.Ref.Pt
  | 24 => node 17
  | 25 => node 16
  | j => Realize.corner j

def dest (v : PhysicalTest.Point) (j : Nat) := pt v (model j) - pt v O

theorem full (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    Realize.Fan ℱ (F X) v := by
  have g := h.legacy box
  exact g.fan box (Sample.ends box h.align g.corners h.time h.taper)
    ((Realize.interface_limit box h.align.height h.align.depth h.align.radial h.cot
      h.taper).congr' (Eventually.of_forall fun i => (X i).split.symm))
    (Sample.strip.child box h.align.height) (Sample.strip.tail box g.corners h.time)

set_option maxHeartbeats 800000 in
theorem old_limit (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (j : Fin 30) :
    Tendsto (fun i => (X i).ptAt j.val) ℱ (𝓝 (dest v j.val)) := by
  have k := full h box
  by_cases s : j.val < 24
  · have z : dest v j.val = relative v j.val := by
      let p : Fin 24 := ⟨j.val,s⟩
      change dest v p.val = relative v p.val
      clear_value p
      fin_cases p <;> rfl
    rw [z]
    exact k.fixed.corners _ s
  have a : j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨
      j.val = 28 ∨ j.val = 29 := by omega
  rcases a with e|e|e|e|e|e <;> rw [e]
  · exact k.fixed.split
  · exact h.extra25 box
  · exact k.endpoints 26 (by decide)
  · exact k.endpoints 27 (by decide)
  · exact k.endpoints 28 (by decide)
  · exact k.endpoints 29 (by decide)

end Finish
end
end Bloom.Plan.MeshCert
