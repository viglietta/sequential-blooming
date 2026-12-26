import Blooming.AngularSmallSeedFrame

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

open MeshCert (Scaled chart gap name Local Seam)
variable {p : Planes n} {κ : ℝ}

theorem scaled {j : Face n} {u : V} {c : ℝ} (h : Support p.raw j u c) (y : V) :
    Scaled (gap p j y) (c - dot y u) := by
  obtain ⟨l,q,m,v⟩ := h
  refine ⟨l,q,?_⟩
  change (p.raw.offset j:ℝ) - dot (real (p.raw.normal j)) y = _
  rw [m,v,dot_left,dot_swap,mul_sub]

theorem Graph.localCert (e : Graph a p.raw f δ κ) : Local a p f δ κ := by
  intro g y
  have eq (k : Nat) (h : k ≤ n) :
      constant f k - dot y (normal a f k) =
      f.height k (dot a.R y) (dot a.D y) - dot a.S y := by
    rw [dot_swap a.R,dot_swap a.D,dot_swap a.S]
    linarith only [affine a f k h y]
  cases g with
  | data i =>
    have u := scaled (e.panel i.val (Nat.le_of_lt_succ i.isLt)) y
    rw [eq _ (Nat.le_of_lt_succ i.isLt)] at u
    exact u
  | endPlane =>
    have u := scaled e.guard y
    have g : constant f n + κ * 830 - dot y (endNormal a f κ) =
        f.guard κ (dot a.R y) (dot a.D y) - dot a.S y := by
      rw [endNormal,dot_plus,dot_right,dot_swap y a.R,Mesh.Frame.guard]
      linarith only [eq n le_rfl]
    rw [g] at u
    exact u
  | side =>
    have u := scaled e.side y
    have g : 0 - dot y ((-1:ℝ) • a.D - δ • a.S) = dot a.D y + δ * dot a.S y := by
      rw [dot_minus,dot_right,dot_right,dot_swap y a.D,dot_swap y a.S]
      ring
    rw [g] at u
    exact u

theorem Fit.graph (e : Fit b a f) (d : Sound a) (p : 0 < component a.D) :
    Graph a b.planes.raw f (sideRatio a) (Scale.kappa b.t) :=
  ⟨e.panel,e.guard,e.side d p⟩

theorem Fit.localCert (e : Fit b a f) (d : Sound a) (p : 0 < component a.D) :
    Local a b.planes f (sideRatio a) (Scale.kappa b.t) :=
  (e.graph d p).localCert

theorem Fit.seam (e : Fit b a f) (k : 0 < b.taper) (h : 0 ≤ b.cot) : Seam a b.planes := by
  refine ⟨b.taper,b.cot,by exact_mod_cast k,by exact_mod_cast h,fun y => ⟨1,zero_lt_one,?_⟩⟩
  change ((-750*b.taper:ℚ):ℝ) -
    dot (real (b.cot • b.S - b.D - b.taper • b.R)) y = _
  simp only [chart,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat,transport_sub,
    transport_smul,e.base,e.depth,e.radial]
  rw [dot_swap,dot_minus,dot_minus,dot_right,dot_right,dot_swap y a.R,dot_swap y a.D,
    dot_swap y a.S]
  ring

open Compact Compact.Emit

theorem generated (v : Fixed) {b : Seed (Logic.N (register v))}
    {f : Mesh.Frame (Logic.N (register v))} {c : ℝ} (fit : Fit b a f)
    (s : b.planes.Positive) (z : Scale.Small (MachineGraph.scaleBudget (register v)) c b.t)
    (tiny : c ≤ 1/4096) (steps : ∀ i, ((b.item i).mass:ℝ) ≤ allowance (register v) b.t i) :
    (Spare.weight (register v) (spare v.m v.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register v) s.body)^2 ≤ 1/4 :=
  from_steps v s.signs fit.strip z tiny (fun i => (fit.mass i).symm.le.trans (steps i))

end
end Bloom.Angular.Fan
