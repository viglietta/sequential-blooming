import Blooming.AngularSmallSensePress
import Blooming.AngularSmallSenseArcBand
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace Dock
variable {r : stages x.input} {i : Fin (dim x)} {K : ℝ} {t : Time}

structure Stock (f : Angular.Sense.Fine z (allowance z)) (x : Sample) (K : ℝ) : Prop
    extends Stable f x K where
  rates : Rated z x
  press : ∀ {u}, Pitch x z K u (swing z x) → Pressed f x u

namespace Launch
variable (l : Launch x r i) (a : Angular.Sense.flags x.input r .guard = true)
variable (m : Stock f x K)
include l a m

theorem prior (w : Match x r i z K t) :
    ∃ D, |D-floorL z x.input (Angular.Sense.panel z x.input) (Angular.Sense.code x.input r)| ≤
      fault z x.input (allowance z) ∧
      PhysicalLock.Low (body x) r i (D-drop (curveA z x) (curveB z x)) := by
  obtain ⟨j,d⟩ := w.prior _ m.rates.range.1 m.rates.range.2
  have p := m.press (u:=time.sweep r i j)
    ⟨m.rates.range,(l.original j).1,center x r,l.seated,d⟩
  have b := lower_open f m.large m.sig p.contact.position p.contact.gap (l.open_at _ a)
  rw [l.stored] at b
  let u := gapAt x (time.sweep r i j) 22
  let v := drop (curveA z x) (curveB z x)
  have q : |u + v - floorL z x.input (Angular.Sense.panel z x.input)
      (Angular.Sense.code x.input r)| ≤ fault z x.input (allowance z) := by
    unfold floorL
    rw [abs_le]
    unfold u gapAt v
    constructor <;> linarith only [abs_le.mp b]
  have h := shifted_bound f x.input _ q m.rates.valid
  refine ⟨_,q,j,?_⟩
  rw [add_sub_cancel_right] at h ⊢
  exact p.site.lower f m.large m.box (Local.a22 x) h

theorem moment (w : Match x r i z K t) :
    ∃ s : Snap f x.input (Angular.Sense.panel z x.input) (body x) r i .entry
      (Angular.Sense.code x.input r) (Local.height x (Trial.base z x.input) (time.sweep r i t) 4),
      s.g = shade x (Trial.base z x.input) (time.sweep r i t) 4 := by
  have u := l.moving w.same
  have g := l.open_at t a
  have v := m.align u
  have b := m.sense u g
  have p := l.cap m.toStable a w.same
  have small : -Local.height x (Trial.base z x.input) (time.sweep r i t) 4 ≤
      sizeError z x.input (allowance z) := by
    have j : |Local.height x (Trial.base z x.input) (time.sweep r i t) 4| ≤ travel z x.input :=
      q_bound (graph x.input).bounds (p.decoded (Reference.triangle_ok _))
    unfold sizeError
    linarith only [abs_le.mp j,f.unit x.input]
  obtain ⟨c,e,h⟩ := b.error small
  obtain ⟨D,t₁,q₁⟩ := l.prior a m w
  exact ⟨⟨_,c,D,_,_,_,p,e,t₁,v.right_read m.large m.sig (l.stored t) g,
    m.rates.valid,q₁,⟨t,(v.pair m.large m.sig (l.stored t) m.box g).2⟩,fun _ => ⟨t,h⟩⟩,rfl⟩

end Launch
end Dock
end
end Bloom.Plan.MeshCert.Accuracy
