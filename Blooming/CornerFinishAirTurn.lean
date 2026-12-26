import Blooming.CornerFinishAirspace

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
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}

namespace PostA
set_option maxHeartbeats 1200000

def shot := pulseAt state .A .first

theorem positive_real (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (r : Fin 3) (q : r = 1 ∨ r = 2) :
    ∀ᶠ i in ℱ, ∀ e : View (X i) (some .a) shot,
    ∀ y, (body (X i)).onFace (number e.panel) y →
      0 < evaluate upper.real .first r
        (Spatial.sq (((F X i).body.hinge ((F X i).index .A)).w)) (e.place y) := by
  have a := project (p:=shot) h box (a:=some .a) (by decide)
    (gear_limit h box (j:=.A) (by decide)) (score:=evaluate upper.real .first r)
    (smooth _ _ _) (positive box r q)
  filter_upwards [a] with i t e y hy
  have b := bound hy (linear upper.real e .first r
    (Spatial.sq (((F X i).body.hinge ((F X i).index .A)).w))) (strict:=true) (fun k u => by
      rw [e.side] at u
      exact ⟨(t e k u).le,fun _ => t e k u⟩)
  exact b.2 rfl

theorem early (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p : Pose (X i), Set (X i) state p →
      ∀ y : (body (X i)).Point, mark (X i) y = some .a →
      ∀ t : Time, 0 < t.val → t.val ≤ 1/2 →
      0 < upper.real.val (loc (time.rest p) ((X i).specimen.index .A) y t) := by
  filter_upwards [positive_real h box 1 (.inl rfl),positive_real h box 2 (.inr rfl)]
    with i a b p hp y hy t pos hi
  let d := (X i).specimen
  let j := d.index .A
  let φ (r : Time) := denom (d.body.hinge j).w r.val *
    upper.real.val (loc (time.rest p) j y r)
  have q : Quad φ := projected _ ((reflected (X i) y (j:=.A) (by decide)).mpr
    (by rw [hy];decide)) _
  let e : View (X i) (some .a) shot := ⟨face y.face,hy,
    fun r => put (time.rest p) j (Piece.first.atTime r), fun r => clocked hp .A _⟩
  have u : number e.panel = y.face := number_face _
  have eq (r : Fin 3) : e.place y.p r = loc (time.rest p) j y (Piece.first.atTime r) := by
    rw [View.place,u]
    rfl
  have l := a e y.p (by rw [u];exact y.mem)
  have k := b e y.p (by rw [u];exact y.mem)
  rw [show e.place y.p = _ from funext eq] at l k
  have f : 0 ≤ φ time.start :=
    mul_nonneg (denom_pos ..).le (lift_off hp hy)
  apply pos_of_mul_pos_right _ (denom_pos (d.body.hinge j).w t.val).le
  exact positive_half q f l k t pos hi

theorem flight (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ k : Label, k = none ∨ k = some .B →
      Separate (X i) state .A (some .a,k) := by
  filter_upwards [early h box,away.transfer h box (by decide) signed.2]
    with i low up k e p hp y z hy hz _ still t pos hit
  have g : mark (X i) z = none ∨ mark (X i) z = some .B := by
    rw [hz];exact e
  rw [←stationary _ _ still t] at hit
  rcases le_total t.val (1/2) with l|l
  · have f := low p hp y hy t pos l
    rw [hit,grounded hp g] at f
    exact f.false
  have r : away.strip.contains t := ⟨l,t.property.2⟩
  have v := up.1 (some .a) (by decide) p hp y hy t r
  have u := up.2 k (by rcases e with rfl|rfl <;> decide) p hp z hz t r
  rw [hit] at v
  rw [Half.opp] at u
  exact (neg_pos.mp u).not_ge v.le

end PostA
end Finish
end
end Bloom.Plan.MeshCert
