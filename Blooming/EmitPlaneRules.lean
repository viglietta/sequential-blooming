import Blooming.EmitPlaneMinor

namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

structure Data where
  E : Form
  G : Form
  delta : Form
  axis : Form
  κ : ℝ
  η : ℝ
  τ : ℝ
  a : ℝ
  p : ℝ
  r : ℝ
  cs : ℝ

def up : Form := (0,1)
def mix (d : Data) (s : Table) (j : ℝ) : Form :=
  j • (d.cs • s (some .C)) + (1-j) • s none - (d.η*j*(1-j)) • up

structure Laws (d : Data) (s : Table) : Prop where
  κ : 0 < d.κ
  η : 0 < d.η
  τ : 0 < d.τ
  p : 0 < d.p
  r : d.r < 1
  order : d.p < d.r
  E : s (some .E) = (1/2:ℝ) • s (some .A) + d.η • d.E
  G : s (some .G) = (1/2:ℝ) • s (some .A) + d.η • d.G
  V : ∃ b : ℝ, s (some .V) = b • s (some .C) + d.a • s (some .Q) + d.τ • d.axis
  W : s (some .guard) = s (some .Q) + d.κ • d.delta
  P : s (some .P) = mix d s d.p
  R : s (some .R) = mix d s d.r

inductive Move
  | plus | minus | pH | pC | rH | rC | rP
  | e | g | ge | qw | iq | iw

def pick (L : List Key) : Key → Option Move
  | some .R =>
    if none ∈ L then
      if some .C ∈ L then some .minus else
      if some .P ∈ L then some .plus else some .rH
    else if some .C ∈ L then
      if some .P ∈ L then some .minus else some .rC
    else if some .P ∈ L then some .rP else none
  | some .P =>
    if none ∈ L then
      if some .C ∈ L then some .minus else some .pH
    else if some .C ∈ L then some .pC else none
  | some .V =>
    if some .C ∈ L then
      if some .Q ∈ L then some .iq else
      if some .guard ∈ L then some .iw else none
    else none
  | some .guard => if some .Q ∈ L then some .qw else none
  | some .G =>
    if some .A ∈ L then some .g else
    if some .E ∈ L then some .ge else none
  | some .E => if some .A ∈ L then some .e else none
  | _ => none

def modified (d : Data) (s : Table) : Move → Form
  | .plus => up
  | .minus => -up
  | .pH => d.cs • s (some .C) - (d.η*(1-d.p)) • up
  | .pC => s none - (d.η*d.p) • up
  | .rH => d.cs • s (some .C) - (d.η*(1-d.r)) • up
  | .rC => s none - (d.η*d.r) • up
  | .rP => d.cs • s (some .C) - s none + (d.η*(d.r+d.p-1)) • up
  | .e => d.E
  | .g => d.G
  | .ge => d.G - d.E
  | .qw => d.delta
  | .iq => d.axis
  | .iw => (d.τ/d.κ) • d.axis - d.a • d.delta

def normal (d : Data) (s : Table) (L : List Key) (j : Key) : Form :=
  match pick L j with
  | none => s j
  | some r => modified d s r

def first (d : Data) (s : Table) (L : List Key) :=
  change s (some .R) (normal d s L (some .R))
def second (d : Data) (s : Table) (L : List Key) :=
  change (first d s L) (some .P) (normal d s L (some .P))
def third (d : Data) (s : Table) (L : List Key) :=
  change (second d s L) (some .V) (normal d s L (some .V))
def fourth (d : Data) (s : Table) (L : List Key) :=
  change (third d s L) (some .guard) (normal d s L (some .guard))
def fifth (d : Data) (s : Table) (L : List Key) :=
  change (fourth d s L) (some .G) (normal d s L (some .G))
def sixth (d : Data) (s : Table) (L : List Key) :=
  change (fifth d s L) (some .E) (normal d s L (some .E))

theorem done (d : Data) (s : Table) (L : List Key) : sixth d s L = normal d s L := by
  funext j
  rcases j with _|j
  · rfl
  cases j <;> rfl

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
