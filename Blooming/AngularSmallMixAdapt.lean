import Blooming.AngularSmallMixData

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}

def merge (d : Setup) (l r : ℚ) : Setup :=
  {d with pMix := l,rMix := r}

theorem merge_fast {d : Fixed → Setup} {l r h : Fixed → ℚ} (c : ℚ)
    (u : Q encode (fun v => (d v).u)) (m : Q encode l) (n : Q encode r) (a : Q encode h)
    (probe : Vector encode (fun v => (d v).probe)) (axial : Q encode (fun v => (d v).axial))
    (t : ∀ i, Q encode (fun v => (d v).triangle i)) :
    Quick (fun v => align c v (merge (d v) (l v) (r v)) (h v)) :=
  align_fast (d:=fun v => merge (d v) (l v) (r v)) c u a m n probe axial t

theorem fast_setup {d : Fixed → Setup} {y h : Fixed → ℚ} (c : ℚ)
    (u : Q encode (fun v => (d v).u)) (m : Q encode y) (a : Q encode h)
    (probe : Vector encode (fun v => (d v).probe)) (axial : Q encode (fun v => (d v).axial))
    (t : ∀ i, Q encode (fun v => (d v).triangle i)) :
    Quick (fun v => fit c v (d v) (y v) (h v)) :=
  merge_fast (d:=d) c u (quick c m).1 (quick c m).2 a probe axial t

variable {d : Setup} {h : ℚ}

theorem merge_valid (c : ℚ) (v : Fixed) (l r : ℚ) (e : Near d.u) (a : Angle h)
    (t : Triangle d.triangle) : Range (align c v (merge d l r) h) :=
  align_range (d:=merge d l r) c v e a t

theorem valid (c : ℚ) (v : Fixed) (y : ℚ) (e : Near d.u) (a : Angle h)
    (t : Triangle d.triangle) : Range (fit c v d y h) :=
  merge_valid c v (l c v y) (r c v y) e a t

theorem merge_split (c : ℚ) (v : Fixed) (d : Setup) (l r x : ℚ)
    (m : (0 ≤ (l:ℝ) ∧ (l:ℝ) ≤ 999/1000) ∧ (0 ≤ (r:ℝ) ∧ (r:ℝ) ≤ 999/1000)) :
    MeshCert.Probe.splitTest (build c v (fill (merge d l r) x)) = true :=
  split_general c v (fill (merge d l r) x) m

theorem split (pos : 0 < c) (lim : c ≤ 1/4096) (v : Fixed) (d : Setup)
    (e : Band y) (h : ℚ) :
    MeshCert.Probe.splitTest (build c v (fit c v d y h)) = true :=
  merge_split c v d (l c v y) (r c v y) (half (build c v (applyTo c v d y)) h)
    (mix_test pos lim v e)

end
end Bloom.Plan.EmitPlane.Instrument.Blend
