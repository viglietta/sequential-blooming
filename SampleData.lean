import Blooming.EmitPlaneField
import Blooming.BitMachineBoolean
import Blooming.CompactPrint

namespace Bloom.Checking.Sampling
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn Complexity Bloom.Plan.EmitPlane

abbrev Plane := ℚ × ℚ × ℚ × ℚ
abbrev Point := ℚ × ℚ × ℚ

noncomputable def val (h : Plane) (p : ℝ × ℝ × ℝ) : ℝ :=
  h.1 * p.1 + h.2.1 * p.2.1 + h.2.2.1 * p.2.2 + h.2.2.2

noncomputable def real (p : Point) : ℝ × ℝ × ℝ := (p.1, p.2.1, p.2.2)

def evalQ (h : Plane) (p : Point) : ℚ :=
  h.1 * p.1 + h.2.1 * p.2.1 + h.2.2.1 * p.2.2 + h.2.2.2

def drop (h : Plane) : Plane := (h.2.1, h.2.2.1, 0, h.2.2.2)

def root (h : Plane) : Plane :=
  (0 - h.2.1 * h.1⁻¹, 0 - h.2.2.1 * h.1⁻¹, 0, 0 - h.2.2.2 * h.1⁻¹)

def sub (h k : Plane) : Plane :=
  (h.1 - k.1, h.2.1 - k.2.1, h.2.2.1 - k.2.2.1, h.2.2.2 - k.2.2.2)

def project (hs : List Plane) : List Plane :=
  hs.map drop ++ hs.flatMap fun h => hs.map fun k => sub (root h) (root k)

def candidates (rs : List ℚ) : List ℚ :=
  [0] ++ rs ++ rs.map (fun r => r - 1) ++ rs.map (fun r => r + 1) ++
    rs.flatMap fun r => rs.map fun s => (r + s) * (1 / 2)

def lift (hs : List Plane) (q : Point) : List Point :=
  (candidates (hs.map fun h => evalQ (root h) q)).map fun x => (x, q.1, q.2.1)

def step (hs : List Plane) (xs : List Point) : List Point := xs.flatMap (lift hs)

def samples (hs : List Plane) : List Point :=
  step hs (step (project hs) (step (project (project hs)) [(0,0,0)]))

variable {X α : Type}

def PlaneQ (w : X → Word) (h : X → Plane) : Prop :=
  Q w (fun x => (h x).1) ∧ Q w (fun x => (h x).2.1) ∧
  Q w (fun x => (h x).2.2.1) ∧ Q w (fun x => (h x).2.2.2)

def PointQ (w : X → Word) (q : X → Point) : Prop :=
  Q w (fun x => (q x).1) ∧ Q w (fun x => (q x).2.1) ∧ Q w (fun x => (q x).2.2)

abbrev Cost (α : Type) := ∀ {X : Type}, (X → Word) → (X → α) → Prop

def Enum (C : Cost α) (w : X → Word) (xs : X → List α) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃v : Y → Word⦄ (f : Y → X), Fast v (fun y => w (f y)) →
    ∀ P : Y → α → Prop,
      (∀ {Z : Type} {u : Z → Word} (g : Z → Y) (a : Z → α),
        Fast u (fun z => v (g z)) → C u a → Can u (fun z => P (g z) (a z))) →
      Can v (fun y => ∃ a ∈ xs (f y), P y a)

end Bloom.Checking.Sampling
