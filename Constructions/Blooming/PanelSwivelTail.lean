import Blooming.PanelSwivelChannel
import Blooming.PlanContact
namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Dock (prefixQ center Aligned Offset)
open Release (twist)
open Scale (nu)
open Set
variable {z : ℚ} {K : ℝ} {r : stages x.input} {i : Fin (dim x)}

open Angular.Sense.Local (body viewed pos)
open Trend (carry)
open Spatial.Solid (put)

theorem tail_free (x : Sample) {j : Flag} (e : j ≠ .guard) :
    x.specimen.index j ∉ x.specimen.tail := by
  have a (m : ℕ) (p : m ≤ x.specimen.n) :
      Sum.inl j ∉ Pattern.segment m p := by
    induction m with
    | zero => simp [Pattern.segment]
    | succ m ih => simp [Pattern.segment,ih]
  change Pattern.idx (Sum.inl j) ∉ _
  simpa [Realize.Data.tail,e] using a _ le_rfl

theorem carry_free {j : Flag} (e : j ≠ .guard) (a : Fin (dim x) → Time) (t : Time) (p : V) :
    carry x (put a (x.specimen.index j) t) p = carry x a p := by
  rw [Trend.carry_eq,Trend.carry_eq]
  exact outside a _ (tail_free x e) p t

theorem same_tail {j : Flag} (e : j ≠ .guard) (b : i = x.specimen.index j) (s t : Time) (p : V) :
    carry x (time.sweep r i s) p = carry x (time.sweep r i t) p := by
  have h (u : Time) : time.sweep r i u = put (time.rest r) i (if r i then time.rev u else u) := rfl
  rw [h,h,b,carry_free e,carry_free e]

theorem seen (u : Fin (dim x) → Time) (k : ℕ) :
    viewed x u k = prefixQ x u (carry x u (pos x k)) :=
  ((body x).common u (wall x.input) (origin x.input) (pos x k)).symm

theorem follows {j : Flag} (e : j ≠ .guard) (b : i = x.specimen.index j) {s t : Time}
    {a : V → V} (m : ∀ p, prefixQ x (time.sweep r i s) p =
      a (prefixQ x (time.sweep r i t) p)) (k : ℕ) :
    viewed x (time.sweep r i s) k = a (viewed x (time.sweep r i t) k) := by
  rw [seen,seen,m,same_tail e b s t]

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
