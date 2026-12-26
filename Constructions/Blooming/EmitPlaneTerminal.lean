import Blooming.EmitPlaneProduced
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {n : ℕ} (b : Seed n)

def charge (b : Seed n) (f : Ridge → ℚ) (k : ℕ) :=
  (((List.finRange n).take k).map (fun i => f (b.item i))).sum

theorem next_charge (f : Ridge → ℚ) (i : ℕ) (h : i < n) :
    charge b f (i+1) = charge b f i + f (b.item ⟨i,h⟩) := by
  have z : i < (List.finRange n).length := by simpa using h
  simp [charge,List.take_succ_eq_append_getElem z]

def along (z : Ridge) := z.mass*z.slope
def level (z : Ridge) := z.mass*z.start*z.slope

theorem strip_eq (m : ℕ) (h : m ≤ n) :
    b.strip m = (b.S + charge b along m • b.R - charge b Ridge.mass m • b.D,
      charge b level m) := by
  induction m with
  | zero => simp [Seed.strip,charge]
  | succ i ih =>
    rw [Seed.strip,dite_eq_left (show i < n from h),ih (Nat.le_of_succ_le h),
      next_charge _ _ _ h,next_charge _ _ _ h,next_charge _ _ _ h]
    simp only [Seed.jump,along,level,Prod.mk_add_mk]
    congr 1
    module

theorem terminal (r d t : ℚ) (hr : b.κ*r = charge b along n)
    (hd : b.κ*d = charge b Ridge.mass n) (ht : b.κ*t = charge b level n) :
    fulfills b r d t := by
  unfold fulfills Seed.guard
  rw [strip_eq b n le_rfl,← hr,← hd,← ht]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add,Prod.smul_fst]
    module
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  ring

open Compact.Emit
def ratio (c : ℚ) (v : Fixed) (f : Ridge → ℚ) := total c v f / step c v ^ 3

theorem equality {c : ℚ} (pos : 0 < c) (lim : c ≤ limit) (v : Fixed) (f : Ridge → ℚ) :
    (output c v).κ * ratio c v f = charge (output c v) f (size v) := by
  have t := (Instrument.small pos (lim.trans (limit_le.trans (by norm_num))) v).pos
  have k : 0 < step c v := by exact_mod_cast t
  change (step c v * step c v * step c v) * _ = _
  rw [show step c v * step c v * step c v = step c v ^ 3 by ring,
    ratio,mul_div_cancel₀ _ (pow_pos k 3).ne',charge,
    List.take_of_length_le (List.length_finRange (n:=size v)).le]
  rfl

def raw (c : ℚ) (v : Fixed) : Input :=
  bind (output c v) (ratio c v along) (ratio c v Ridge.mass) (ratio c v level)

theorem realizes {c : ℚ} (pos : 0 < c) (lim : c ≤ limit) (v : Fixed) :
    Realizes (raw c v) (output c v).planes :=
  produced (terminal _ _ _ _ (equality pos lim v _) (equality pos lim v _) (equality pos lim v _))

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
