import Blooming.EmitPlaneSlant
import Blooming.PanelTipTransfer
import Blooming.EmitPlaneFinish

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Compact.Emit Pattern

def Working (x : Sample) (u : Fin (dim x) → Time) :=
  ∀ j, u (flag (register x.input) j) = if Route.work j then time.finish else time.start

namespace Working
variable {x : Sample} {u : Fin (dim x) → Time}

theorem viewing (h : Working x u) : Trend.Viewing x u :=
  ⟨congrArg Subtype.val (h .P),congrArg Subtype.val (h .R),congrArg Subtype.val (h .V),
    congrArg Subtype.val (h .C),congrArg Subtype.val (h .Q)⟩

theorem base (h : Working x u) : Base x u :=
  ⟨congrArg Subtype.val (h .A),congrArg Subtype.val (h .a)⟩

theorem open_gate (h : Working x u) : (u (Spatial.Panel.gate (size x.input))).val = 1 :=
  congrArg Subtype.val (h .guard)

theorem push (x : Sample) (b : Bits x.input) (k : Pass.Position x.input) (z : Time) :
    Working x (Forge.push x.input b k z) := Forge.push_ok

theorem both {q : ℚ} (p : 0 < q)
    (a : ∀ u, Working x u → Pass.valid q x.input (remaining (v:=x.input) u) → Contact.Four x u) :
    Forge.Through x ∧ Forge.Continue x := by
  constructor
  · intro b k g h z
    exact a _ (push x b k z) (Pass.through_valid p x.input b k z g h)
  intro z _ h
  exact a _ (push x (Forge.chosen x.input) .z z) (Pass.resumed p h)

end Working

namespace Trend
variable (g : Trend ℱ c X truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}
include g
theorem separated (w : ∀ i, Working (X i) (s i)) :
    ∀ᶠ i in ℱ, Pass.valid (c i) (X i).input (remaining (v:=(X i).input) (s i)) →
      Contact.Four (X i) (s i) := by
  have v := fun i => (w i).viewing
  filter_upwards [g.fine,g.allow.eventually (eventually_ge_atTop 2000000000),
    g.work v (fun i => (w i).base),g.slant v,g.upper_transfer v (fun i => (w i).open_gate)] with i f t b l r h
  have y := b f
  exact Pass.result (h:=f) ⟨y.negative,y.first,y.second,r f,l f⟩ (g.lim i) t
    (g.eq i) (w i).open_gate h

theorem work_pass :
    ∀ᶠ i in ℱ, Forge.Through (X i) ∧ Forge.Continue (X i) := by
  let β := fun i => {u : Fin (dim (X i)) → Time // Working (X i) u}
  let z : ∀ i, β i := fun i =>
    ⟨_, Working.push (X i) (Forge.chosen (X i).input) .z time.finish⟩
  have h := Contact.throughout (ℱ:=ℱ) z
    (fun i u => Pass.valid (c i) (X i).input (remaining (v:=(X i).input) u.val) →
      Contact.Four (X i) u.val)
    (fun u => g.separated (s:=fun i => (u i).val) (fun i => (u i).property))
  exact h.mono fun i r => Working.both (g.pos i) (fun u b => r ⟨u,b⟩)

end Trend

theorem through_stable : Forge.Stable Forge.Through :=
  fun g => g.work_pass.mono fun _ m => m.1

theorem continue_stable : Forge.Stable Forge.Continue :=
  fun g => g.work_pass.mono fun _ m => m.2
end
end Bloom.Plan.MeshCert.Accuracy
