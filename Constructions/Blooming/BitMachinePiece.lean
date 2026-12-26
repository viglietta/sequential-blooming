import Blooming.BitMachineBoolean
import Blooming.UniformSignScalar

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
open Radical.Uniform (Scalar Dictionary)
variable {A B C X Y : Type} {w : X → Word} {v : Y → Word} {l : X → List ℚ}

inductive Pieces (w : X → Word) (P : (X → A) → Prop) : (X → A) → Prop
  | leaf {x} : P x → Pieces w P x
  | branch {c : X → Prop} [DecidablePred c] {x y} :
    Can w c → Pieces w P x → Pieces w P y → Pieces w P (fun a => if c a then x a else y a)

def Known (w : X → Word) (x : X → A) := Pieces w (fun f => ∃ z, f = fun _ => z) x

variable {P : (X → A) → Prop} {Q : (X → B) → Prop} {T : (X → C) → Prop}
    {x : X → A} {y : X → B}

theorem Pieces.lift (h : Pieces w P x) (f : X → A → B)
    (k : ∀ a, P a → Pieces w Q (fun t => f t (a t))) :
    Pieces w Q (fun t => f t (x t)) := by
  induction h with
  | leaf e => exact k _ e
  | @branch c _ a b ch _ _ i j =>
    have d : (fun t => f t (if c t then a t else b t)) =
        fun t => if c t then f t (a t) else f t (b t) := by funext t;split <;> rfl
    rw [d]
    exact .branch ch i j

theorem Pieces.map (h : Pieces w P x) (f : A → B)
    (k : ∀ a, P a → Q (fun t => f (a t))) : Pieces w Q (fun t => f (x t)) :=
  h.lift (fun _ => f) (fun a ha => .leaf (k a ha))

theorem Pieces.pair (a : Pieces w P x) (b : Pieces w Q y) (f : A → B → C)
    (k : ∀ u v, P u → Q v → T (fun t => f (u t) (v t))) :
    Pieces w T (fun t => f (x t) (y t)) :=
  a.lift (fun t u => f u (y t)) (fun u hu =>
    b.lift (fun t v => f (u t) v) (fun v hv => .leaf (k u v hu hv)))

theorem Pieces.can (a : Pieces w P x) (f : X → A → Prop)
    (k : ∀ u, P u → Can w (fun t => f t (u t))) :
    Can w (fun t => f t (x t)) := by
  induction a with
  | leaf e => exact k _ e
  | @branch c _ a b ch _ _ i j =>
    refine ((ch.and i).or (ch.not.and j)).change ?_
    intro t
    by_cases e : c t <;> simp [e]

namespace Known

theorem const (a : A) : Known w (fun _ => a) := .leaf ⟨_,rfl⟩

theorem change {z : X → A} (a : Known w x) (e : ∀ t, x t = z t) :
    Known w z := (funext e : x = z) ▸ a

theorem bind (a : Known w x) (f : X → A → B) (g : ∀ u, Pieces w Q (fun t => f t u)) :
    Pieces w Q (fun t => f t (x t)) :=
  Pieces.lift a f (by rintro _ ⟨u,rfl⟩;exact g u)

theorem use (a : Known w x) (f : X → A → B) (g : ∀ u, Known w (fun t => f t u)) :
    Known w (fun t => f t (x t)) := a.bind f g

theorem map (a : Known w x) (f : A → B) : Known w (fun t => f (x t)) :=
  a.use (fun _ => f) (fun _ => const _)

theorem pair (a : Known w x) (b : Known w y) (f : A → B → C) :
    Known w (fun t => f (x t) (y t)) := a.use (fun t u => f u (y t)) (fun u => b.map (f u))

theorem can (a : Known w x) (f : X → A → Prop) (g : ∀ u, Can w (fun t => f t u)) :
    Can w (fun t => f t (x t)) :=
  Pieces.can a f (by rintro _ ⟨u,rfl⟩;exact g u)

theorem test (a : Known w x) (f : A → Prop) : Can w (fun t => f (x t)) :=
  a.can (fun _ => f) (fun _ => Can.const _)

theorem branch {c : X → Prop} [DecidablePred c] {a b : X → A}
    (h : Can w c) (u : Known w a) (v : Known w b) :
    Known w (fun t => if c t then a t else b t) := Pieces.branch h u v

theorem bool {b : X → Bool} (h : Can w (fun t => b t = true)) : Known w b := by
  apply (branch h (const true) (const false)).change
  intro t
  cases b t <;> rfl

end Known

def SignAccess := ∀ {X : Type} {w : X → Word} {l : X → List ℚ} {x : X → K},
  Scalar w x l → ∀ t, Can w (fun a => (x a).sign = t)

end Bloom.Search.Binary.Turn
