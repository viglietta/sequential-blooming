import Blooming.AngularSmallSenseHeight
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}
open Spatial.Panel
variable {a : Fan.Axes} {D : table v} {u : Fin (size v+16) → Time}

theorem lower_open (h : Fine c L) (large : 2000000000 ≤ L)
    (sig : Signal c v (panel c v) a D)
    {f : Fin (size v+16+1)} {P : V} {r d target : ℝ}
    (fp : Footprint h v a (projectW v D u f P) r d)
    (m : |dot a.S (D.relative u f (origin v) P) - target| ≤ fault c v L / 2)
    (o : (u (gate (size v))).val = 1) :
    |gapW v D u f P a - (response c v (panel c v) (remaining (v:=v) u) r d - target)| ≤
      fault c v L := by
  simpa only [o,sub_self,zero_mul,sub_zero] using gap_close h large sig fp m

structure Contact (h : Fine c L) (v : Fixed) (a : Fan.Axes) (D : table v)
    (u : Fin (size v+16) → Time) (f : Fin (size v+16+1)) (P : V) (r d target : ℝ) : Prop where
  position : Footprint h v a (projectW v D u f P) r d
  gap : |dot a.S (D.relative u f (origin v) P) - target| ≤ fault c v L / 2

open Trial (edge tip sensor base)

structure Transfer (h : Fine c L) (v : Fixed) (a : Fan.Axes) (D : table v)
    (u : Fin (size v+16) → Time) (X : V) (q g : ℝ) : Prop where
  plane : dot (D.plane (wall v)) X = D.offset (wall v)
  position : Footprint h v a X ((panel c v) .tx) ((panel c v) .ty)
  edge : |g - (edge (base c v) (tip c v) + (rates h.pos v).kd * dot a.S (mapW v D u X))| ≤
    fault c v L / 4
  angle : let r := rates h.pos v
    |r.c₀*q - (r.c₀*sensor (base c v) (tip c v) +
      (r.ks-r.kd) * dot a.S (mapW v D u X))| ≤ fault c v L / 4

theorem Transfer.upper {X : V} (s : Transfer h v a D u X q g)
    (lim : c ≤ Forge.limit) (large : 2000000000 ≤ L)
    (sig : Signal c v (panel c v) a D) (o : (u (gate (size v))).val = 1) :
    TipData h v (panel c v) (remaining (v:=v) u) q g := by
  let r := rates h.pos v
  have m : |dot a.S (mapW v D u X) - up c v (panel c v) (remaining (v:=v) u)| ≤ fault c v L/50 := by
    simpa only [o,sub_self,zero_mul,add_zero,up] using height h large sig s.plane s.position u
  have n := (abs_nonneg _).trans m
  have k : |r.kd| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [r.kd_lo,r.kd_hi]
  have j : |r.ks-r.kd| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [r.kd_lo,r.kd_hi,r.ks_lo,r.ks_hi]
  apply Trial.tip_data h lim v
  · have z := mul_le_mul k m (abs_nonneg _) zero_le_one
    rw [←abs_mul] at z
    unfold r at z
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp s.edge,abs_le.mp z,n]
  have z := mul_le_mul j m (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at z
  unfold r at z
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp s.angle,abs_le.mp z,n]

end
end Bloom.Angular.Sense
