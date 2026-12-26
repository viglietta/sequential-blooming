import SampleEnum

namespace Bloom.Checking.Sampling
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn Complexity Bloom.Plan.EmitPlane
variable {X : Type} {w : X → Word} {h k : X → Plane} {p : X → Point}
variable {hs : X → List Plane} {qs : X → List Point} {rs : X → List ℚ}

theorem PlaneQ.drop (s : PlaneQ w h) : PlaneQ w (fun x => Sampling.drop (h x)) :=
  ⟨s.2.1,s.2.2.1,Q.const 0,s.2.2.2⟩

theorem PlaneQ.root (s : PlaneQ w h) : PlaneQ w (fun x => Sampling.root (h x)) :=
  ⟨(Q.const 0).sub (s.2.1.mul s.1.inv), (Q.const 0).sub (s.2.2.1.mul s.1.inv),
   Q.const 0, (Q.const 0).sub (s.2.2.2.mul s.1.inv)⟩

theorem PlaneQ.sub (s : PlaneQ w h) (t : PlaneQ w k) :
    PlaneQ w (fun x => Sampling.sub (h x) (k x)) :=
  ⟨s.1.sub t.1, s.2.1.sub t.2.1, s.2.2.1.sub t.2.2.1, s.2.2.2.sub t.2.2.2⟩

theorem PlaneQ.eval (s : PlaneQ w h) (t : PointQ w p) :
    Q w (fun x => evalQ (h x) (p x)) :=
  (((s.1.mul t.1).add (s.2.1.mul t.2.1)).add (s.2.2.1.mul t.2.2)).add s.2.2.2

theorem project_enum (s : Enum PlaneQ w hs) :
    Enum PlaneQ w (fun x => project (hs x)) := by
  unfold project
  apply Enum.append
  · exact Enum.map s (fun _ => drop) (fun _ _ _ z => z.drop)
  refine Enum.flatMap s (fun x h => (hs x).map fun k => sub (root h) (root k)) ?_
  intro Y v f h t u
  refine Enum.map (Enum.via s f t) (fun y k => sub (root (h y)) (root k)) ?_
  intro Z a g k b c
  exact (u.root.via g b).sub c.root

theorem candidates_enum (s : Enum Q w rs) :
    Enum Q w (fun x => candidates (rs x)) := by
  unfold candidates
  refine Enum.append (Enum.append (Enum.append (Enum.append ?_ s) ?_) ?_) ?_
  · exact Enum.single (fun _ _ => Q.const 0)
  · exact Enum.map s (fun _ r => r - 1) (fun _ _ _ t => t.sub (Q.const 1))
  · exact Enum.map s (fun _ r => r + 1) (fun _ _ _ t => t.add (Q.const 1))
  refine Enum.flatMap s (fun x r => (rs x).map fun q => (r+q)*(1/2)) ?_
  intro Y v f r t u
  refine Enum.map (Enum.via s f t) (fun y q => (r y+q)*(1/2)) ?_
  intro Z a g k b c
  exact ((Q.via u g b).add c).mul (Q.const (1/2))

theorem step_enum (s : Enum PlaneQ w hs) (t : Enum PointQ w qs) :
    Enum PointQ w (fun x => step (hs x) (qs x)) := by
  refine Enum.flatMap t (fun x => lift (hs x)) ?_
  intro Y v f q a b
  have e : Enum Q v (fun y => (hs (f y)).map (fun h => evalQ (root h) (q y))) := by
    refine Enum.map (Enum.via s f a) (fun y h => evalQ (root h) (q y)) ?_
    intro Z u g h r p
    exact p.root.eval (b.via g r)
  refine Enum.map (candidates_enum e) (fun y r => (r,(q y).1,(q y).2.1)) ?_
  intro Z u g r k z
  exact ⟨z,b.1.via g k,b.2.1.via g k⟩

theorem samples_enum (s : Enum PlaneQ w hs) :
    Enum PointQ w (fun x => samples (hs x)) := by
  apply step_enum s
  apply step_enum (project_enum s)
  apply step_enum (project_enum (project_enum s))
  exact Enum.single (fun _ _ => ⟨Q.const 0,Q.const 0,Q.const 0⟩)

end Bloom.Checking.Sampling
