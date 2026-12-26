import Blooming.CornerBoxSeedResult

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

def Law (ℱ : Filter α) (Y : α → V) (a : V) (d : ℝ) :=
  ∃ R : α → V, Tendsto R ℱ (𝓝 a) ∧ Tendsto (fun i => dot (R i) (Y i)) ℱ (𝓝 d)

def ByPlane (ℱ : Filter α) (Y : α → V) (v : PhysicalTest.Point) (f : Plane) :=
  Law ℱ Y (pt v f.N) (eval v f.B - dot (pt v f.N) (pt v O))

theorem Law.ofEq {a : V} {d : ℝ} (q : ∀ i, dot a (Y i) = d) : Law ℱ Y a d :=
  ⟨_,tendsto_const_nhds,tendsto_const_nhds.congr' (Eventually.of_forall fun i => (q i).symm)⟩

theorem Law.scale {a : V} {d : ℝ} (h : Law ℱ Y a d) (t : ℝ) :
    Law ℱ Y (t • a) (t*d) := by
  obtain ⟨R,s,q⟩ := h
  exact ⟨_,s.const_smul t,(q.const_mul t).congr'
    (Eventually.of_forall fun _ => (dot_left ..).symm)⟩

theorem ByPlane.scaled {a : V} {d : ℝ} (h : Law ℱ Y a d) (t : ℝ) {f : Plane}
    (e : pt v f.N = t • a)
    (o : eval v f.B - dot (pt v f.N) (pt v O) = t*d) : ByPlane ℱ Y v f := by
  unfold ByPlane
  rw [o,e]
  exact h.scale t

theorem ByPlane.constant {a : V} {d : ℝ} {f : Plane}
    (e : pt v f.N = a) (o : eval v f.B - dot (pt v f.N) (pt v O) = d)
    (q : ∀ i, dot a (Y i) = d) : ByPlane ℱ Y v f := by
  unfold ByPlane
  rw [o,e]
  exact Law.ofEq q

theorem ByPlane.normalized {f : Plane} (h : ByPlane ℱ Y v f) :
    ByPlane ℱ Y v (Cert.Ref.normalized f) := by
  refine ByPlane.scaled h (1 / eval v f.N.y) ?_ ?_
  · change (((1:Int):ℝ) / eval v f.N.y) • pt v f.N = _
    rw [Int.cast_one]
  change eval v f.B / eval v f.N.y -
    dot ((((1:Int):ℝ) / eval v f.N.y) • pt v f.N) (pt v O) = _
  rw [dot_left,Int.cast_one]
  ring

theorem ByPlane.toPt {f : Plane} {k : Nat} (h : ByPlane ℱ Y v f)
    (q : Cert.Ref.On realRoot v f (node k)) : Law ℱ Y (pt v f.N) (dot (pt v f.N) (relative v k)) := by
  change dot (pt v f.N) (pt v (node k)) = eval v f.B at q
  rw [relative,dot_minus,q];exact h

theorem Law.solve {a b c x : V} (h : dot a (cross b c) ≠ 0)
    (r : Law ℱ Y a (dot a x)) (s : Law ℱ Y b (dot b x)) (t : Law ℱ Y c (dot c x)) :
    Tendsto Y ℱ (𝓝 x) := by
  obtain ⟨_,r,q⟩ := r
  obtain ⟨_,s,u⟩ := s
  obtain ⟨_,t,w⟩ := t
  exact tend_rows h r s t q u w

def Rows (v : PhysicalTest.Point) (i j k : Nat) :=
  cross (pt v (Cert.Ref.old j)-pt v (Cert.Ref.old i))
    (pt v (Cert.Ref.old k)-pt v (Cert.Ref.old i))

theorem fixed {a : V} {d : ℝ} (h : Law ℱ Y a d) {i j k : Nat}
    (t : ℝ) (p : Rows v i j k = t • a)
    (q : dot a (pt v (Cert.Ref.old i)-pt v O) = d) : ByPlane ℱ Y v (base i j k) := by
  refine ByPlane.scaled h t p ?_
  change dot (Rows v i j k) (pt v (Cert.Ref.old i)) - dot (Rows v i j k) (pt v O) = _
  rw [←dot_minus,p,dot_left,q]

end Past
end
end Bloom.Plan.MeshCert
