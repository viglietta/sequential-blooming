import Blooming.PanelScope

namespace Bloom.Realize.Skyline
noncomputable section
open Spatial Spatial.Panel.Strip
open Trace (Flag)
open Cert.Ref
open Cert.Ref.Panel (eval delta pt relative)
open Filter Topology
open PhysicalTest (Point)
open Plan.MeshCert (mark atMark)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

set_option maxHeartbeats 250000
set_option maxRecDepth 8192

variable {mode : Bool}

theorem clocks {j : Flag} (h : used j) (a : j ≠ .R) :
    z mode j = refTime v rel (oldFace j) := by
  cases mode <;> cases j <;> first | rfl | contradiction

def travelTime (v : Point) (mode : Bool) := if mode then reachTurn v 3 else smallTurn v

theorem rotation_amount (box : Cert.Brackets bounds v) (p : Spatial.V) :
    refAct v (setQ mode) .c p = turn (arm v) (travelTime v mode) p := by
  cases mode
  · let o := pt v (node (anchor .c))
    change o-pt v O + turn (Panel.W v .c) (eval v stop) (p-(o-pt v O)) = _
    have a : turn (Panel.W v .c) (eval v stop) (pt v O-o) = pt v O-o :=
      Spatial.axis _ _ (Panel.pivot box .c (.inr rfl)) _
    rw [sub_eq_add_neg p,neg_sub,turn_plus,a,add_comm (o-_),add_assoc,sub_add_sub_cancel,
      sub_self,add_zero,Panel.W_c box,turn_scale]
    rfl
  exact turn_c box 3 p

theorem arrangement (box : Cert.Brackets bounds v) (p : Pt) :
    delta v (step mode p) = spinePrefix.foldr (fold v (z mode))
      (turn (arm v) (travelTime v mode) (delta v p)) := by
  have e (j) (m : j ∈ spinePrefix) := clocks (v:=v) (mode:=mode) ((by decide : ∀ i ∈ spinePrefix, used i) j m)
  rw [replace_path _ _ e,step,apply_event,apply_event]
  have q : refAct v (setQ mode) .c (delta v p) =
      turn (arm v) (travelTime v mode) (delta v p) := rotation_amount box _
  rw [q]
  exact (Spatial.Hinge.initial _ _).symm

theorem flight (h : Fan ℱ F v) (box : Cert.Brackets bounds v)
    {P : α → Spatial.V} {p : Pt} (r : Tendsto P ℱ (𝓝 (delta v p))) :
    Tendsto (fun i => (F i).follow (z mode) (Pattern.fixedRoute .Q) (P i)) ℱ (𝓝 (delta v (step mode p))) := by
  rw [arrangement box]
  apply h.fixed.travel (z mode) (l:=spinePrefix) (by decide)
  cases mode
  · have q := h.step (z false) (.inl rfl) (h.step (z false) (.inr rfl) r)
    change Tendsto _ _ (𝓝 (turn _ (0 * betaTurn v) (turn _ (1 * smallTurn v) _))) at q
    rw [zero_mul,one_mul] at q
    simp at q
    exact q
  exact h.split (z true) (k:=3) (full box) r

def Slab.dir (b : Slab) : Spatial.V := (b.x,b.y,b.z)
theorem expand (v : Point) (b : Slab) (x : Pt) :
    eval v (score b x) = dot b.dir (delta v x) - (b.cut:ℝ) := by rfl

theorem above (box : Cert.Brackets bounds v) {b : Slab} {x : Pt}
    (h : Cert.Expr.positive bounds (score b x-2) = true) :
    (b.cut:ℝ) + 2 < dot b.dir (delta v x) := by
  have q := Cert.Expr.pos Cert.realRoot box h
  change 0 < eval v (score b x) - ((2:ℤ):ℝ) at q
  rw [expand,Int.cast_ofNat] at q
  linarith only [q]

def gauge (v : Point) (b : Slab) (x : Pt) :=
  (b.cut:ℝ) + 2 < dot b.dir (delta v x)

structure TestPath (mode : Bool) where
  send : Pt → Pt
  rule : send = step mode

def TestPath.good (u : TestPath mode) (j : Option Flag) : Bool :=
  (lit mode j).all (fun i => Cert.Expr.positive bounds (score (choose mode j) (u.send (corner i))-2)) &&
  [788,831].all (fun r => [0,8].all (fun d => [-(9/4096),0].all (fun h =>
    Cert.Expr.positive bounds (score (choose mode j) (u.send (O + mark r d h))-2))))

theorem TestPath.checked (a : TestPath mode) {j : Option Flag} (u : j ∈ beyond) : a.good j = true := by
  obtain ⟨b,rfl⟩ := a
  exact rises mode j u

variable (a : TestPath mode)

theorem clears {j : Option Flag} (u : j ∈ beyond) (box : Cert.Brackets bounds v)
    {i : Nat} (m : i ∈ lit mode j) :
    gauge v (choose mode j) (a.send (corner i)) := by
  have t := a.checked u
  simp only [TestPath.good,Bool.and_eq_true,List.all_eq_true] at t
  have gen (b : Slab) (x : Pt) (h : Cert.Expr.positive bounds (score b x-2) = true) :
      gauge v b x := above box h
  exact gen (choose mode j) (a.send (corner i)) (t.1 i m)

theorem gap_score {P : α → Spatial.V} {p : Spatial.V} (w : Spatial.V)
    (h : Tendsto P ℱ (𝓝 p)) {b : α → ℝ} (l : Tendsto b ℱ (𝓝 0))
    {k : ℝ} (g : k + 2 < dot w p) :
    ∀ᶠ i in ℱ, dot (-w) (P i) + mag (-w) * b i ≤ -(k + 1) := by
  have c : Tendsto (fun _ : α => -w) ℱ (𝓝 (-w)) := tendsto_const_nhds
  have t := (tend_dot c h).add (l.const_mul (mag (-w)))
  rw [show dot (-w) p = -dot w p by simp [dot];ring,mul_zero,add_zero] at t
  exact t.eventually (ge_mem_nhds (show -dot w p < -(k+1) by linarith))

theorem translated {P : α → Spatial.V} {p : Pt} (w : Slab)
    (h : Tendsto P ℱ (𝓝 (delta v p))) {b : α → ℝ} (l : Tendsto b ℱ (𝓝 0))
    (g : gauge v w p) :
    ∀ᶠ i in ℱ, dot (-w.dir) (P i) + mag (-w.dir) * b i ≤ -((w.cut:ℝ) + 1) :=
  gap_score w.dir h l g

theorem TestPath.follows (a : TestPath mode) (h : Fan ℱ F v) (box : Cert.Brackets bounds v)
    {P : α → Spatial.V} {p : Pt} (r : Tendsto P ℱ (𝓝 (delta v p))) :
    Tendsto (fun i => (F i).follow (z mode) (Pattern.fixedRoute .Q) (P i)) ℱ (𝓝 (delta v (a.send p))) := by
  rw [a.rule]; exact flight h box r

theorem barrier (h : Fan ℱ F v) (box : Cert.Brackets bounds v)
    {P : α → Spatial.V} {p : Pt} (r : Tendsto P ℱ (𝓝 (delta v p)))
    {j : Option Flag} (g : gauge v (choose mode j) (a.send p)) :
    ∀ᶠ i in ℱ, ∀ s, Shows (F i) (z mode) s → ∀ f, member f →
      dot (-(choose mode j).dir) (Spatial.Panel.place (F i).body s f (P i)) ≤
        -((↑(choose mode j).cut:ℝ) + 1) := by
  have b : Tendsto (fun i => mag (P i)) ℱ (𝓝 (mag (delta v p))) := (tend_dot r r).sqrt
  have u : Tendsto (fun _ : α => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have m := h.tail.mul (u.add b)
  rw [zero_mul] at m
  filter_upwards [translated (p:=a.send p) (choose mode j) (a.follows (p:=p) h box r) m g] with i a s b f m
  exact ((F i).drift m b _ (P i)).trans a

end
end Bloom.Realize.Skyline
