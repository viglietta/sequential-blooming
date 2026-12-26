import Blooming.CornerFinishQuadratic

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

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}

def evaluate (m : Half) (s : Piece) (i : Fin 3) (k : ℝ) (y : Fin 3 → V) :=
  coefficient i (fun r => (1 + (s.atTime r).val ^ 2 * k) * m.val (y r))

def Linear (f : V → ℝ) := ∃ u : V, ∃ c : ℝ, ∀ y, f y = dot u y + c

theorem Linear.minus {f g : V → ℝ} (h : Linear f) (t : Linear g) :
    Linear (fun y => f y - g y) := by
  obtain ⟨u,c,r⟩ := h
  obtain ⟨w,d,a⟩ := t
  refine ⟨u-w,c-d,fun y => ?_⟩
  dsimp only
  rw [r,a,dot_swap (u-w),dot_minus,dot_swap _ u,dot_swap _ w]
  ring

theorem Linear.scale {f : V → ℝ} (h : Linear f) (t : ℝ) :
    Linear (fun y => t * f y) := by
  obtain ⟨u,c,r⟩ := h
  refine ⟨t • u,t*c,fun y => ?_⟩
  dsimp only
  rw [dot_left,r,mul_add]

variable {p : Fin 3 → Flag → ℝ}

theorem linear (m : Half) (e : View x a p) (s : Piece) (i : Fin 3) (k : ℝ) :
    Linear (fun y => evaluate m s i k (e.place y)) := by
  have h (r : Fin 3) : Linear (fun y =>
      (1+(s.atTime r).val^2*k)*m.val (e.place y r)) := by
    apply Linear.scale
    obtain ⟨u,c,q⟩ := affine_path (body x) (e.clock r) ((body x).tree.path (number e.panel)) m.w
    refine ⟨u,c-m.c,fun y => ?_⟩
    dsimp only
    rw [Half.val,View.place,Solid.world,q]
    ring
  unfold evaluate coefficient
  by_cases t : i = 1
  · simp only [t,ite_true]
    exact (((h 1).scale 4).minus (h 0)).minus (h 2)
  simp only [ite_eq_right t]
  exact h i

theorem smooth (m : Half) (s : Piece) (i : Fin 3) :
    Continuous (fun z : ℝ × (Fin 3 → V) => evaluate m s i z.1 z.2) := by
  unfold evaluate coefficient Half.val dot
  by_cases t : i = 1 <;> simp only [t,ite_true,ite_false] <;> fun_prop

def Pass (v : PhysicalTest.Point) (p : Fin 3 → Flag → ℝ) (a : Label) (m : Half)
    (s : Piece) (k : ℝ) :=
  ∀ t, a ∈ rows t → ∀ i : Fin 3, 0 < evaluate m s i k (fun r => trace v (p r) a (target v t))

theorem pass_all (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) {m : Half}
    {s : Piece} {k : ℝ} {K : α → ℝ} (l : Tendsto K ℱ (𝓝 k)) (ok : Pass v p a m s k) :
    ∀ᶠ i in ℱ, ∀ e : View (X i) a p, ∀ y, (body (X i)).onFace (number e.panel) y →
      ∀ r : Fin 3, 0 < evaluate m s r (K i) (e.place y) := by
  by_cases q : Flag.guard ∈ steps a
  · exact Eventually.of_forall fun _ e => ((permitted e) q).elim
  have u (r : Fin 3) := project (p:=p) h box q l (score:=evaluate m s r) (smooth m s r)
    (fun t ht => ok t ht r)
  filter_upwards [eventually_all.mpr u] with i hi e y hy r
  have b := bound hy (linear m e s r (K i)) (strict:=true) (fun t ht => by
    rw [e.side] at ht
    exact ⟨(hi r e t ht).le,fun _ => hi r e t ht⟩)
  exact b.2 rfl

end Finish
end
end Bloom.Plan.MeshCert
