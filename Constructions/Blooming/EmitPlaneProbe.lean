import Blooming.EmitPlaneData

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

abbrev Probe := Cert.Ref.Axes.Slot → ℚ

def rise (x : Hit) := spacing x.1 * ((x.2.val:ℚ)+1)

def pointData (u : Probe) (x : Hit) : Probe := fun i =>
  let a := (Cert.Ref.Axes.base10 (groupAt x) i:ℚ)/10
  match i with
  | .a => a + extraL x
  | .b => a + rise x
  | .c => a + extraU x
  | _ => u i

def axisDet (d : Probe) := (d .rx-d .px)*(d .ty-d .py) - (d .ry-d .py)*(d .tx-d .px)
def axisA (d : Probe) := ((d .b-d .a)*(d .ty-d .py)-(d .ry-d .py)*(d .c-d .a)) / axisDet d
def axisB (d : Probe) := ((d .rx-d .px)*(d .c-d .a)-(d .b-d .a)*(d .tx-d .px)) / axisDet d
def axisC (d : Probe) := d .a - d .px*axisA d - d .py*axisB d

def ridge (c : ℚ) (u : Probe) (x : Hit) : Ridge :=
  let d := pointData u x
  ⟨(step c x.1 ^ 4 * price x) * axisB d,-axisA d / axisB d,-axisC d / axisA d⟩

theorem quotient {X : Type} {w : X → Word} {a b : X → ℚ}
    (h : Q w a) (g : Q w b) : Q w (fun x => a x / b x) :=
  (h.mul g.inv).change fun _ => by simp only [div_eq_mul_inv]

private theorem grouped (z : Group → ℚ) :
    Q input (fun x => z (groupAt x)) := by
  have a := select (kind_time .X) (Q.const (z .X)) (Q.const (z .Y))
  have b := select (kind_time .aux) (Q.const (z .aux)) a
  apply Fast.change (select (kind_time .selector) (Q.const (z .selector)) b)
  intro x
  cases h : group (d:=x.1) (atSite x) <;> simp [groupAt,h]

theorem data_fast {p : Fixed → Probe} (t : ∀ i, Q encode (fun x => p x i))
    (i : Cert.Ref.Axes.Slot) :
    Q input (fun x => pointData (p x.1) x i) := by
  have a (i) := grouped fun g => (Cert.Ref.Axes.base10 g i : ℚ)/10
  cases i with
  | a => exact (a _).add extraL_time
  | b => exact (a _).add ((Q.via spacing_time Sigma.fst (outer encode size)).mul
      ((from_unary (idx encode size)).add (Q.const 1)))
  | c => exact (a _).add extraU_time
  | _ => exact (t _).lift size

theorem ridge_fast {p : Fixed → Probe} (c : ℚ) (t : ∀ i, Q encode (fun x => p x i)) :
    RidgeFast input (fun x => ridge c (p x.1) x) := by
  have q := data_fast t
  have dx := (q .rx).sub (q .px)
  have dy := (q .ry).sub (q .py)
  have u := (q .tx).sub (q .px)
  have v := (q .ty).sub (q .py)
  have a := (q .b).sub (q .a)
  have b := (q .c).sub (q .a)
  have d := (dx.mul v).sub (dy.mul u)
  have ar := quotient ((a.mul v).sub (dy.mul b)) d
  have br := quotient ((dx.mul b).sub (a.mul u)) d
  have cr := ((q .a).sub ((q .px).mul ar)).sub ((q .py).mul br)
  have e : Q input (fun x => step c x.1 ^ 4) := (power (step_time c) 4).lift size
  exact ⟨(e.mul price_time).mul br,quotient ar.neg br,quotient cr.neg ar⟩

end
end Bloom.Plan.EmitPlane.Instrument
