import Blooming.RealizePulse
import Blooming.RealizeSite

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Filter Topology Spatial PhysicalTest
open Cert.Ref
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

def Order (D : Data) := ∀ σ i r, r ∈ tests → Test.applies σ i r = true →
    Block D (pulse σ i ((r.p:ℝ)/r.q))

theorem target_list (v : Point) (r : Test) :
    vertices (centered (Panel.pt v O) (testRow v r)) =
      (targets r).map (fun k =>
        shift (Panel.pt v O) (Cert.Expr.point Cert.realRoot v (place r.setting r.dst k))) := by
  simp only [vertices,centered,replace,testRow,Cert.Expr.row,Test.pose,targets,
    List.map_cons,List.map_map,Function.comp_def]

theorem Limit.one (lim : Limit ℱ F v) (box : Cert.Brackets bounds v)
    {σ : Settings} {i : Flag} {r : Test}
    (m : r ∈ tests) (e : r.applies σ i = true) :
    ∀ᶠ u in ℱ, Block (F u) (pulse σ i ((r.p:ℝ)/r.q)) := by
  obtain ⟨ne,_,_,src,dst,hx,hy,hu⟩ := table r m
  have g : (testRow v r).Transverse := (order Cert.realRoot box r m).2
  apply block ne (centered_positive (Panel.pt v O) g)
  · exact lim.site src.1 (pulse_time v e src) hx
  · exact lim.site src.1 (pulse_time v e src) hy
  · intro p h
    rw [target_list] at h
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp h
    exact lim.site dst.1 (pulse_time v e dst) (hu j jm)

local instance : Fintype Flag := Fintype.ofList flags (by intro i;cases i <;> decide)

theorem Limit.order (lim : Limit ℱ F v) (box : Cert.Brackets bounds v) :
    ∀ᶠ u in ℱ, Order (F u) := by
  unfold Order
  rw [eventually_all]
  intro σ
  rw [eventually_all]
  intro i
  apply members tests
  intro r m
  by_cases e : Test.applies σ i r = true
  · exact (lim.one box m e).mono (fun _ g _ => g)
  · exact Eventually.of_forall (fun _ a => False.elim (e a))

theorem Order.blocked {D : Data} (h : Order D) {x : Bloom.Pose (D.n+16)} {i : Flag}
    (p : D.body.motion.Weak x (D.index i)) : Trace.blocked (D.setting x) i = false := by
  cases g : Trace.blocked (D.setting x) i with
  | false => rfl
  | true =>
    rw [Cert.Ref.table,List.any_eq_true] at g
    obtain ⟨r,m,e⟩ := g
    let w : Time := ⟨_,ratio_ok m⟩
    have u := signal D x i
    exact False.elim (h _ _ r m e _ (fun j => u j w) (p _))

variable {m : Nat} {A : Type} [DecidableEq A]
theorem rows {t : Logic.Test m A} {d : Solid (Logic.N t+16)}
    {s : Plan.Table (n:=Logic.N t) d} (h : Order ⟨_,d,s⟩)
    {x y : Reading.Positions t} (arc : Motion.Arc d.motion.Weak x y) :
    Trace.Permitted (Reading.Setting t x) (Reading.Setting t y) := by
  obtain ⟨j,rfl,safe⟩ := arc
  rcases Pattern.cover t j with ⟨i,rfl⟩|⟨u,rfl⟩
  · exact .inr ⟨i,h.blocked (x:=x) (i:=i) safe,by simp only [Reading.Setting,Pattern.step_flag]⟩
  · exact .inl (Pattern.step_slot t x u).1.symm

end
end Bloom.Realize
