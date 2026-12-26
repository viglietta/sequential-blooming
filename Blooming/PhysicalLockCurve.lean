import Blooming.PhysicalLockMotion

namespace Bloom.PhysicalLock.Ray
noncomputable section
open Spatial Set
variable {n : Nat} {d : Solid n} {s : Fin n → Time} (r : Ray d s)

def repose (v : Fin n → Time) : Ray d v :=
  ⟨r.a,r.b,r.distinct,r.x,r.y,r.first,r.second,r.scale,r.triangle⟩

variable {z : ℝ → Fin n → Time}

theorem q_cont (h : ∀ i, Continuous fun t => (z t i).val) (p : V) :
    Continuous fun t => (r.repose (z t)).q p := by
  change Continuous fun t => r.scale *
    (dot (d.plane r.b) (d.relative (z t) r.a r.b p) - d.offset r.b)
  have c := relative_cont d h r.a r.b p
  unfold dot
  fun_prop

theorem g_cont (h : ∀ i, Continuous fun t => (z t i).val) (p : V) :
    Continuous fun t => (r.repose (z t)).g p := by
  change Continuous fun t => dot r.triangle.side (d.relative (z t) r.a r.b p-r.triangle.u)
  have c := relative_cont d h r.a r.b p
  unfold dot
  fun_prop

theorem C_cont (h : ∀ i, Continuous fun t => (z t i).val)
    (pos : ∀ t, 0 < (r.repose (z t)).q r.y) :
    Continuous fun t => (r.repose (z t)).C :=
  (r.g_cont h r.y).neg.div (r.q_cont h r.y) (fun t => (pos t).ne')

def sample (x : Pose n) (i : Fin n) (w : ℝ → Time) (t : ℝ) :=
  r.repose (time.sweep x i (w t))

def trace (x : Pose n) (i : Fin n) {w : ℝ → Time} (h : Continuous fun t => (w t).val)
    (pos : ∀ t, 0 < (r.sample x i w t).q r.y)
    (side : ∀ t ∈ Icc (0:ℝ) 1, (r.sample x i w t).q r.x < 0 → (r.sample x i w t).Covered) :
    Curve d x i where
  q t := (r.sample x i w t).q r.x
  g t := (r.sample x i w t).g r.x
  C t := (r.sample x i w t).C
  cq := r.q_cont (sweep_cont x i h) _
  cg := r.g_cont (sweep_cont x i h) _
  cc := r.C_cont (sweep_cont x i h) pos
  patches t a _ := ⟨w t,r.sample x i w t,rfl,rfl,rfl,pos t,side t a⟩

end
end Bloom.PhysicalLock.Ray
