import Blooming.EmitPlaneField
import Blooming.ScaleDyadic
import Bridge.EmitRat

namespace Bloom.Plan.EmitPlane
open Search.Binary.Gen Complexity ConvexUnfolding SectionI.Reg
open SectionC.SourceRounding
noncomputable section
variable {X : Type} {w : X → Word} {b : X → Nat} {x : X → ℚ}

theorem Q.dyadic (bits : Len w b) :
    Q w (fun a => 1/(2:ℚ)^(b a)) := by
  apply Fast.change (bits.call Bridge.Emit.Q.dyadic_poly)
  intro a
  simp [Bridge.Emit.Q.dyadic_spec,rep,SectionC.DyadicBounds.radius,SectionC.DyadicBounds.power]

theorem Q.root (hx : Q w x) (bits : Len w b) :
    Q w (fun a => floorSqrt (x a) (b a)) := by
  obtain ⟨f,p,e⟩ := hx
  obtain ⟨g,s,d⟩ := bits
  refine ⟨_,Bridge.Emit.Q.round_poly p s,?_⟩
  intro a
  simp [e,d,Bridge.Emit.Q.round_spec,rep]

theorem root_error (x : ℚ) (b : Nat) (h : 0 ≤ (x:ℝ)) :
    0 ≤ (floorSqrt x b : ℝ) ∧
    (floorSqrt x b : ℝ) ≤ Real.sqrt x ∧
    Real.sqrt x < (floorSqrt x b : ℝ) + Scale.dyadic b := by
  obtain ⟨a,c,d⟩ := floorSqrt_bounds x b (by exact_mod_cast h)
  have u : 0 ≤ (floorSqrt x b : ℝ) := by exact_mod_cast a
  have v : (floorSqrt x b : ℝ) * floorSqrt x b ≤ (x:ℝ) := by exact_mod_cast c
  have z : (x:ℝ) < (floorSqrt x b + Scale.dyadic b) * (floorSqrt x b + Scale.dyadic b) := by
    unfold Scale.dyadic
    have j := (Rat.cast_lt (K:=ℝ)).mpr d
    push_cast at j
    exact j
  refine ⟨u,?_,?_⟩
  · nlinarith only [u,v,Real.sq_sqrt h,Real.sqrt_nonneg (x:ℝ)]
  · nlinarith only [u,z,Scale.dyadic_pos b,Real.sq_sqrt h,Real.sqrt_nonneg (x:ℝ)]

end
end Bloom.Plan.EmitPlane
