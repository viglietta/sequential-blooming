import Blooming.PanelFlight
import Blooming.PanelSmall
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
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem origin {j : Option Flag} (g : j ∈ beyond) (u : j ∉ nearList)
    {i : Nat} (m : i ∈ rim j) (h : Fan ℱ F v) :
    Tendsto (fun x => (F x).node i) ℱ (𝓝 (delta v (corner (if i = 24 then 17 else i)))) := by
  have t : ∀ k ∈ beyond, k ∉ nearList → ∀ n ∈ rim k, n < 24 ∨ n = 24 ∨ n = 28 := by decide +kernel
  rcases t j g u i m with e|rfl|rfl
  · rw [ite_eq_right (ne_of_lt e)]
    have q : ∀ a : Fin 24, corner a.val = node a.val := by intro a;fin_cases a <;> rfl
    rw [show corner i = node i from q ⟨i,e⟩];exact h.fixed.corners i e
  · exact h.fixed.split
  exact h.endpoints 28 (by decide)

theorem descend (v : Point) (l : List Face) (p : Pt) :
    delta v (l.reverse.foldl (event rel) p) = l.foldr (refAct v rel) (delta v p) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      apply_event,ih,List.foldr_cons]

variable {mode : Bool}

theorem landing (h : Fan ℱ F v) {j : Option Flag} (g : j ∈ beyond) (u : j ∉ nearList)
    {i : Nat} (m : i ∈ rim j) :
    Tendsto (fun x => (F x).follow (z mode) (pathOut j) ((F x).node i)) ℱ (𝓝 (delta v (land j i))) := by
  have a := (by decide +kernel : ∀ k ∈ beyond, k ∉ nearList → ∀ l ∈ pathOut k, used l) j g u
  rw [land,descend,←replace_path (z:=z mode) (pathOut j) _ (fun k e => clocks (a k e))]
  exact h.fixed.travel (z mode) a (origin g u m h)

theorem exterior_route (D : Data) {s} (b : Shows D (z mode) s)
    {j : Option Flag} (g : j ∈ beyond) (x : Spatial.V) :
    Spatial.Panel.place D.body s (Pattern.number (j.map Sum.inl)) x =
      D.follow (z mode) (pathOut j) x := by
  cases j with
  | none =>
    change D.body.action.place s (D.body.tree.path 0) x = _
    rw [D.body.tree.root]
    rfl
  | some j =>
    have e : j ≠ .guard := by rintro rfl;exact (by decide : some Flag.guard ∉ beyond) g
    exact D.on_route s (z mode) b j e x

theorem below (box : Cert.Brackets bounds v) {b : Slab} {x : Pt}
    (h : Cert.Expr.positive bounds (-score b x) = true) :
    dot b.dir (delta v x) < (b.cut:ℝ) := by
  have q := Cert.Expr.pos Cert.realRoot box h
  change 0 < -eval v (score b x) at q
  rw [expand] at q
  linarith only [q]

def SafeOut (mode : Bool) (j : Option Flag) (D : Data) := ∀ s, Shows D (z mode) s →
    VertexBound D.table s (j.map Sum.inl) (choose mode j).dir (choose mode j).cut

theorem regular_ok (box : Cert.Brackets bounds v) (h : Fan ℱ F v)
    {j : Option Flag} (g : j ∈ beyond) (u : j ∉ nearList) :
    ∀ᶠ i in ℱ, SafeOut mode j (F i) := by
  have t := lands mode j g u
  simp only [regular,List.all_eq_true] at t
  have a : ∀ᶠ i in ℱ, ∀ k ∈ rim j, dot (choose mode j).dir
      ((F i).follow (z mode) (pathOut j) ((F i).node k)) ≤ (choose mode j).cut := by
    apply members (rim j)
    intro k e
    have l := tend_dot (tendsto_const_nhds (x:=(choose mode j).dir)) (landing (mode:=mode) h g u e)
    exact l.eventually (ge_mem_nhds (below (b:=choose mode j) (x:=land j k) box (t k e)))
  filter_upwards [a] with i r s b y m q
  obtain ⟨k,kc,rfl⟩ := outer_corners g m q
  rw [exterior_route _ b g]
  exact r k kc

theorem near_ok {D : Data} (l : Close D) {j : Option Flag} (g : j ∈ beyond)
    (u : j ∈ nearList) : SafeOut mode j D := by
  intro s b y m q
  obtain ⟨k,kc,rfl⟩ := outer_corners g m q
  rw [exterior_route _ b g]
  have a := l.tiny (mode:=mode) u kc
  have c : choose mode j = ⟨100,100,100,80000⟩ := by
    simp only [nearList,List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl <;> cases mode <;> rfl
  have d : mag (choose mode j).dir ≤ 200 := by
    have e := mag_sq (choose mode j).dir
    have t : Spatial.sq (choose mode j).dir = 30000 := by rw [c];norm_num [Slab.dir,Spatial.sq,dot]
    nlinarith only [e,t]
  apply (mag_dot ..).trans
  apply (mul_le_mul d a (mag_nn _) (show (0:ℝ) ≤ 200 by norm_num)).trans
  rw [c]
  norm_num

end
end Bloom.Realize.Skyline
