import Blooming.EmitPlaneSeed
import Blooming.CommandFractionRat

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList)
open Target (PointQ)
noncomputable section

variable {X Y : Type} {w : X → Word} {v : Y → Word} {a : X → ℚ}
    {n k : X → Nat} {b : ∀ x, Seed (n x)} {p q r : X → Support}
    {u z : X → PointQ}

theorem Q.neg (h : Q w a) : Q w (fun x => -a x) :=
  ((Q.const 0).sub h).change fun _ => by simp

theorem Vector.const (t : PointQ) : Vector w (fun _ => t) :=
  ⟨Q.const _,Q.const _,Q.const _⟩

theorem Vector.via (h : Vector w u) (j : Y → X) (e : Fast v (fun x => w (j x))) :
    Vector v (fun x => u (j x)) :=
  ⟨h.fst.via j e,h.snd.via j e,h.thd.via j e⟩

theorem Vector.sub (h : Vector w u) (g : Vector w z) : Vector w (fun x => u x - z x) :=
  ⟨h.fst.sub g.fst,h.snd.sub g.snd,h.thd.sub g.thd⟩

def Support.pack (s : Support) : Word :=
  pairWords (ratWord s.1.1) (pairWords (ratWord s.1.2.1)
    (pairWords (ratWord s.1.2.2) (ratWord s.2)))

structure PlaneFast (w : X → Word) (p : X → Support) : Prop where
  normal : Vector w (fun x => (p x).1)
  offset : Q w (fun x => (p x).2)

namespace PlaneFast
theorem pack (s : PlaneFast w p) : Fast w (fun x => Support.pack (p x)) :=
  s.normal.fst.pair (s.normal.snd.pair (s.normal.thd.pair s.offset))

theorem via (h : PlaneFast w p) (j : Y → X) (e : Fast v (fun x => w (j x))) :
    PlaneFast v (fun x => p (j x)) := ⟨h.normal.via j e,h.offset.via j e⟩

theorem const (t : Support) : PlaneFast w (fun _ => t) :=
  ⟨Vector.const _,Q.const _⟩

theorem add (s : PlaneFast w p) (t : PlaneFast w q) :
    PlaneFast w (fun x => p x + q x) := ⟨s.normal.add t.normal,s.offset.add t.offset⟩

theorem scale (h : Q w a) (s : PlaneFast w p) :
    PlaneFast w (fun x => a x • p x) := ⟨s.normal.scale h,h.mul s.offset⟩

theorem meet (s : PlaneFast w p) (t : PlaneFast w q) (f : PlaneFast w r) :
    Vector w (fun x => Support.meet (p x) (q x) (r x)) := by
  have l := t.normal.cross f.normal
  have det := s.normal.dot l
  exact (((l.scale s.offset).add ((f.normal.cross s.normal).scale t.offset)).add
    ((s.normal.cross t.normal).scale f.offset)).scale det.inv

theorem cap {d : X → PointQ} (s : Vector w u) (t : Vector w z) (g : Vector w d) :
    PlaneFast w (fun x => Support.cap (u x) (z x) (d x)) := by
  have h := (t.sub s).cross (g.sub s)
  have k := h.dot s
  exact ⟨h.scale k,k.mul k⟩

private theorem component (f : Support → ℚ) (e : f 0 = 0)
    (sum : ∀ a b, f (a+b) = f a + f b)
    {j : ∀ x, Fin (n x) → Support} (h : Len w n)
    (s : Q (more w n) (fun t => f (j t.1 t.2))) :
    Q w (fun x => f (((List.finRange (n x)).map (j x)).sum)) := by
  apply Fast.change (sum_rat (a:=fun x i => f (j x i)) h s)
  intro x
  dsimp only
  congr 1
  induction List.finRange (n x) with
  | nil => exact e.symm
  | cons _ _ ih => simp [sum,ih]

theorem total {j : ∀ x, Fin (n x) → Support} (h : Len w n)
    (s : PlaneFast (more w n) (fun t => j t.1 t.2)) :
    PlaneFast w (fun x => ((List.finRange (n x)).map (j x)).sum) :=
  ⟨⟨component (j:=j) (fun z => z.1.1) rfl (fun _ _ => rfl) h s.normal.fst,
    component (j:=j) (fun z => z.1.2.1) rfl (fun _ _ => rfl) h s.normal.snd,
    component (j:=j) (fun z => z.1.2.2) rfl (fun _ _ => rfl) h s.normal.thd⟩,
   component (j:=j) Prod.snd rfl (fun _ _ => rfl) h s.offset⟩

end PlaneFast

theorem Seed.strip_sum {n : Nat} (b : Seed n) (k : Nat) (h : k ≤ n) :
    b.strip k = (b.S,0) + ((List.finRange k).map fun i => b.jump (i.castLE h)).sum := by
  induction k with
  | zero => simp [Seed.strip]
  | succ k ih =>
    rw [Seed.strip,dite_eq_left (show k < n from h),ih (by omega),List.finRange_succ_last,
      List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_singleton,
      List.map_map,← add_assoc]
    rfl

end
end Bloom.Plan.EmitPlane
