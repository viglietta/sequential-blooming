import Blooming.PhysicalTestCollision

namespace Bloom.PhysicalTest
noncomputable section
open Spatial Filter Topology

abbrev Core := V × V × V × V × V
abbrev Pair := V × V

def core (r : Cert.Row ℝ) : Core := (vec r.x,vec r.y,vec r.p,vec r.q,vec r.r)
def pair (e : R3 × R3) : Pair := (vec e.1,vec e.2)

def Near (ε : ℝ) (p r : Cert.Row ℝ) :=
  dist (core p) (core r) < ε ∧
  ∀ e ∈ p.edges, ∃ f ∈ r.edges, dist (pair e) (pair f) < ε

theorem Near.mono {ε δ : ℝ} {p r : Cert.Row ℝ} (l : ε ≤ δ) (h : Near ε p r) :
    Near δ p r := by
  refine ⟨h.1.trans_le l,?_⟩
  intro e m
  obtain ⟨f,r,v⟩ := h.2 e m
  exact ⟨f,r,v.trans_le l⟩

def axis (x : Core) := cross (x.2.2.2.1-x.2.2.1) (x.2.2.2.2-x.2.2.1)
def left (x : Core) := dot (axis x) (x.2.2.1-x.2.1)
def right (x : Core) := dot (axis x) (x.1-x.2.2.1)
def orient (z : Core × Pair) :=
  dot (cross (axis z.1) (z.2.2-z.2.1))
    (left z.1 • (z.1.1-z.2.1) + right z.1 • (z.1.2.1-z.2.1))

theorem continuous_left : Continuous left := by unfold left axis dot cross;fun_prop
theorem continuous_right : Continuous right := by unfold right axis dot cross;fun_prop

theorem continuous_orient : Continuous orient := by
  have c : Continuous axis := by unfold axis cross;fun_prop
  have a : Continuous (fun z : Core × Pair =>
      left z.1 • (z.1.1-z.2.1) + right z.1 • (z.1.2.1-z.2.1)) :=
    ((continuous_left.comp continuous_fst).smul (by fun_prop)).add
      ((continuous_right.comp continuous_fst).smul (by fun_prop))
  have b : Continuous (fun z : Core × Pair => cross (axis z.1) (z.2.2-z.2.1)) := by
    unfold cross;fun_prop
  exact (show Continuous (fun z : V × V => dot z.1 z.2) by unfold dot;fun_prop).comp
    (b.prodMk a)

theorem radius {X : Type} [PseudoMetricSpace X] {f : X → ℝ} (c : Continuous f)
    {x : X} (p : 0 < f x) : ∃ ε : ℝ, 0 < ε ∧ ∀ y, dist y x < ε → 0 < f y := by
  have near : ∀ᶠ y in 𝓝 x, 0 < f y := c.continuousAt.eventually (lt_mem_nhds p)
  obtain ⟨ε,h,g⟩ := Metric.mem_nhds_iff.mp near
  exact ⟨ε,h,fun _ d => g d⟩

theorem uniform {X : Type} (l : List X) {P : X → ℝ → Prop}
    (smaller : ∀ x e d, e ≤ d → P x d → P x e)
    (h : ∀ x ∈ l, ∃ d : ℝ, 0 < d ∧ P x d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ l, P x ε := by
  induction l with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,p,q⟩ := h x List.mem_cons_self
    obtain ⟨v,f,g⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    refine ⟨min u v,lt_min p f,fun y m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact smaller _ _ _ (min_le_left _ _) q
    · exact smaller _ _ _ (min_le_right _ _) (g y m)

theorem signs (r : Cert.Row ℝ) :
    r.Transverse ↔ 0 < r.u ∧ 0 < r.v ∧
      ∀ e ∈ r.edges, 0 < orient (core r,pair e) := by
  have m : Cert.V.dot r.N (r.y-r.p) = -r.u := by
    change dot (vec r.N) (vec r.y-vec r.p) = -dot (vec r.N) (vec r.p-vec r.y)
    rw [Solid.dot_diff,Solid.dot_diff];ring
  constructor
  · rintro ⟨v,y,_,_,g⟩
    have u : 0 < r.u := by linarith
    refine ⟨u,v,fun e a => ?_⟩
    change 0 < r.inside e.1 e.2
    unfold Cert.Row.inside
    rw [Cert.Row.num_hit r u v]
    exact mul_pos (add_pos u v) (g e a)
  · rintro ⟨u,v,g⟩
    refine ⟨v,by linarith,Cert.V.center_seg u v _ _,Cert.Row.hit_plane r u v,?_⟩
    intro e a
    have h : 0 < r.inside e.1 e.2 := g e a
    unfold Cert.Row.inside at h
    rw [Cert.Row.num_hit r u v] at h
    exact pos_of_mul_pos_right h (add_pos u v).le

theorem nearLeft {r : Cert.Row ℝ} (u : 0 < r.u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c, dist c (core r) < ε → 0 < left c :=
  radius continuous_left (x:=core r) u

theorem nearRight {r : Cert.Row ℝ} (v : 0 < r.v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c, dist c (core r) < ε → 0 < right c :=
  radius continuous_right (x:=core r) v

theorem nearOrient {r : Cert.Row ℝ} {x : R3 × R3} (g : 0 < orient (core r,pair x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, dist y (core r,pair x) < ε → 0 < orient y :=
  radius continuous_orient (x:=(core r,pair x)) g

theorem close_both {x y : Core} {a b : Pair} {e : ℝ} (l : dist x y < e) (u : dist a b < e) :
    dist (x,a) (y,b) < e := max_lt l u

theorem stable {r : Cert.Row ℝ} (h : r.Transverse) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Cert.Row ℝ, Near ε p r → p.Transverse := by
  obtain ⟨u,v,g⟩ := (signs r).mp h
  obtain ⟨a,ha,lp⟩ := nearLeft u
  obtain ⟨b,hb,rp⟩ := nearRight v
  let P := fun e d => ∀ y, dist y (core r,pair e) < d → 0 < orient y
  obtain ⟨c,hc,pp⟩ := uniform r.edges (P:=P)
    (fun _ _ _ l f y h => f y (h.trans_le l))
    (fun x m => nearOrient (x:=x) (r:=r) (g x m))
  refine ⟨min (min a b) c,lt_min (lt_min ha hb) hc,fun p h => (signs p).mpr ?_⟩
  obtain ⟨⟨l,q⟩,w⟩ := (lt_min_iff.mp h.1).imp_left lt_min_iff.mp
  refine ⟨lp (core p) l,rp (core p) q,fun e m => ?_⟩
  obtain ⟨f,z,d⟩ := h.2 _ m
  exact pp f z (core p,pair e) (close_both w (lt_min_iff.mp d).2)

end
end Bloom.PhysicalTest
