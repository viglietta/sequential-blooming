import SampleData

namespace Bloom.Checking.Sampling
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn Complexity Bloom.Plan.EmitPlane
open ConvexUnfolding.SectionI.Reg (rep)

variable {X Y α β : Type} {w : X → Word} {v : Y → Word}
variable {C : Cost α} {D : Cost β} {xs ys : X → List α}

theorem PlaneQ.via {p : X → Plane} (h : PlaneQ w p)
    (f : Y → X) (k : Fast v (fun y => w (f y))) : PlaneQ v (fun y => p (f y)) :=
  ⟨h.1.via f k, h.2.1.via f k, h.2.2.1.via f k, h.2.2.2.via f k⟩

theorem PointQ.via {p : X → Point} (h : PointQ w p)
    (f : Y → X) (k : Fast v (fun y => w (f y))) : PointQ v (fun y => p (f y)) :=
  ⟨h.1.via f k, h.2.1.via f k, h.2.2.via f k⟩

theorem Enum.via (h : Enum C w xs) (f : Y → X) (k : Fast v (fun y => w (f y))) :
    Enum C v (fun y => xs (f y)) := by
  intro Z u g t
  exact h (fun z => f (g z)) (k.via g t)

theorem Enum.any (h : Enum C w xs) (P : X → α → Prop)
    (s : ∀ {Z : Type} {u : Z → Word} (g : Z → X) (a : Z → α),
        Fast u (fun z => w (g z)) → C u a → Can u (fun z => P (g z) (a z))) :
    Can w (fun x => ∃ a ∈ xs x, P x a) :=
  h id (Fast.self w) P s

theorem Enum.single {a : X → α}
    (h : ∀ {Y : Type} {v : Y → Word} (f : Y → X),
      Fast v (fun y => w (f y)) → C v (fun y => a (f y))) :
    Enum C w (fun x => [a x]) := by
  intro Y v f k P s
  apply (s id _ (Fast.self v) (h f k)).change
  intro y
  simp

theorem Enum.append (h : Enum C w xs) (k : Enum C w ys) :
    Enum C w (fun x => xs x ++ ys x) := by
  intro Y v f t P s
  apply ((h f t P s).or (k f t P s)).change
  intro y
  simp only [List.mem_append]
  grind

theorem Enum.map (h : Enum C w xs) (F : X → α → β)
    (k : ∀ {Y : Type} {v : Y → Word} (g : Y → X) (a : Y → α),
      Fast v (fun y => w (g y)) → C v a → D v (fun y => F (g y) (a y))) :
    Enum D w (fun x => (xs x).map (F x)) := by
  intro Y v f t P s
  have H : Can v (fun y => ∃ a ∈ xs (f y), P y (F (f y) a)) := by
    refine h f t (fun y a => P y (F (f y) a)) ?_
    intro Z u g a e q
    exact s g _ e (k (fun z => f (g z)) a (t.via g e) q)
  apply H.change
  intro y
  simp only [List.mem_map]
  grind

theorem Enum.flatMap (h : Enum C w xs) (F : X → α → List β)
    (k : ∀ {Y : Type} {v : Y → Word} (g : Y → X) (a : Y → α),
      Fast v (fun y => w (g y)) → C v a → Enum D v (fun y => F (g y) (a y))) :
    Enum D w (fun x => (xs x).flatMap (F x)) := by
  intro Y v f t P s
  have H : Can v (fun y => ∃ a ∈ xs (f y), ∃ b ∈ F (f y) a, P y b) := by
    refine h f t (fun y a => ∃ b ∈ F (f y) a, P y b) ?_
    intro Z u g a e q
    refine Enum.any (k (fun z => f (g z)) a (t.via g e) q) (fun z b => P (g z) b) ?_
    intro T r i b l j
    exact s (fun z => g (i z)) b (e.via i l) j
  apply H.change
  intro y
  simp only [List.mem_flatMap]
  grind

theorem Enum.finRange {n : X → Nat} {hs : ∀ x, Fin (n x) → α}
    (l : Len w n) (h : C (more w n) (fun z => hs z.1 z.2))
    (via : ∀ {X Y : Type} {w : X → Word} {v : Y → Word} {a : X → α}, C w a →
      ∀ f : Y → X, Fast v (fun y => w (f y)) → C v (fun y => a (f y))) :
    Enum C w (fun x => (List.finRange (n x)).map (hs x)) := by
  intro Y v f t P s
  let m := fun y => n (f y)
  have L : Len v m := l.via f t
  have S : Can (more v m) (fun z => P z.1 (hs (f z.1) z.2)) := by
    refine s Sigma.fst _ (outer v m) ?_
    exact via h (fun z : Mark m => ⟨f z.1,z.2⟩) ((t.lift m).pair (idx v m))
  apply (Can.any (tag:=fun _ i => rep i.val) (Bloom.Compact.Emit.run L (idx v m)) S).change
  intro y
  simp only [List.mem_map,List.mem_finRange,true_and]
  change (∃ i : Fin (n (f y)), P y (hs (f y) i)) ↔ _
  grind

end Bloom.Checking.Sampling
