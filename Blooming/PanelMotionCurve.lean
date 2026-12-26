import Blooming.PanelMotionChord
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
namespace Motion
open Release (carried delta)
open Swivel (pole speed drive feed)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

open Spatial.Solid (put)
open Finish.Chain (idxP idxR R P Order)
open Pattern (number)
variable {x : Sample} {s : Fin (dim x) → Time}

open Realize (tend_dot tend_cross members)
open Contact (remains signedA)
open Spatial.Panel.Strip (rim)

theorem pass {a b d : α → ℝ} {u v z : ℝ} (ha : Tendsto a ℱ (𝓝 u)) (hb : Tendsto b ℱ (𝓝 v))
    (hd : Tendsto d ℱ (𝓝 z)) (h : chords u v z) : ∀ᶠ i in ℱ, chords (a i) (b i) (d i) := by
  have q := (ha.neg.const_mul 20).add hb
  have e := ((ha.neg.const_mul 401).add (hb.const_mul 40)).sub (hd.const_mul 2)
  exact (q.eventually (lt_mem_nhds h.1)).and (e.eventually (lt_mem_nhds h.2))

variable (g : Trend ℱ c X truth) {u : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (u i))
include g w

theorem target {k : Nat} (h : k ∈ 23 :: remains) :
    Tendsto (fun i => ptA (X i) (u i) k) ℱ (𝓝 (pt truth (panelPt k))) := by
  obtain rfl|e := List.mem_cons.mp h
  · exact (((g.window (fun i => (w i).viewing) (fun i => (w i).base)).1).spot g g.side23).left
  have d : k ≠ 23 := (by decide +kernel : ∀ n ∈ remains, n ≠ 23) _ e
  have m : k ∈ rim (some .a) :=
    (by decide +kernel : ∀ n ∈ remains, n ∈ rim (some .a)) k e
  have q := Realize.Skyline.landing (mode:=false) (j:=some .a) (g.past.flight g.box)
    (by decide) (by decide) m
  rw [panelPt,ite_eq_right d]
  apply q.congr'
  exact Eventually.of_forall fun i =>
    (Realize.Skyline.exterior_route (X i).specimen (Release.shows (w i))
      (j:=some .a) (by decide) ((X i).ptAt k)).symm

theorem swing {k : Nat} (h : k ∈ 23 :: remains) :
    ∀ᶠ i in ℱ, Contact.Four (X i) (u i) → ∀ t : Time, signedA (X i) (run (X i) (u i) t) k < 0 := by
  have j := (g.window (fun i => (w i).viewing) (fun i => (w i).base)).1
  have n := (j.transport g g.wallNormal.left j.normal).left
  have p := target g w h
  have a := p.sub (Swivel.jointC g).left
  rw [sub_zero] at a
  have b := tend_cross (tendsto_const_nhds (x:=pole)) n
  have d := tend_cross (tendsto_const_nhds (x:=pole)) b
  have l : Tendsto (fun i => signedA (X i) (u i) k) ℱ
      (𝓝 (dot (pt truth normal) (pt truth (panelPt k)))) := by
    have y := (tend_dot n (p.sub (j.anchor g).left)).sub g.wallOffset.left
    rw [sub_zero,sub_zero] at y
    apply y.congr'
    exact Eventually.of_forall fun i => congrArg (fun m => m - wallOffset (X i))
      (position (X i) (u i) (wallNormal (X i)) k).symm
  have m : ∀ᶠ i in ℱ, Contact.Four (X i) (u i) → signedA (X i) (u i) k < 0 := by
    rcases List.mem_cons.mp h with rfl|e
    · exact Eventually.of_forall fun _ r => r.2.1
    have c₀ := Cert.Expr.pos Cert.realRoot Reference.at_root.1 (List.all_eq_true.mp initial_pass k e)
    have j : 0 < -dot (pt truth normal) (pt truth (panelPt k)) := c₀
    exact (l.eventually (gt_mem_nhds (neg_pos.mp j))).mono fun _ r _ => r
  obtain ⟨_,_,ctrl⟩ := Swivel.control g
  filter_upwards [ctrl,m,pass l (tend_dot b a) (tend_dot d a) (actual h)] with i f y r o t
  have q := safe r (y o) (span f t).1 (span f t).2
  rw [←approach_gap (w i) f.order t k,sub_add_cancel] at q
  exact q

end Motion
end
end Bloom.Plan.MeshCert.Accuracy
