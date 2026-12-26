import Blooming.SearchGeometry

namespace Bloom.Search.Binary.Gen

variable {A D : Type} {w : A → Word} {v : D → Word} {n : A → Nat}
   {r : ∀ x, Raw (n x)} {s : ∀ x, Pose (n x)}
   {f g : ∀ x, Face (n x)} {i j : ∀ x, Fin (n x)}

structure Source (w : A → Word) {n : A → Nat} (r : ∀ x, Raw (n x)) : Prop where
  width : Len w n
  table : Fast w (fun x => header (r x).data)
  parent : ∀ {D : Type} {v : D → Word} (p : D → A), Fast v (fun x => w (p x)) →
    ∀ (j : ∀ x, Fin (n (p x))), Idx v j → Idx v (fun x => (r (p x)).parent (j x))

theorem Source.via (a : Source w r) (p : D → A) (b : Fast v (fun x => w (p x))) :
    Source v (fun x => r (p x)) where
  width := a.width.via p b
  table := a.table.via p b
  parent j hj := a.parent (p ∘ j) (b.via j hj)

abbrev Mask (w : A → Word) {n : A → Nat} (s : ∀ x, Pose (n x)) :=
   Fast w (fun x => Bridge.hinges (s x))

theorem Mask.test (b : Mask w s) (c : Idx w j) :
    Bit w (fun x => s x (j x)) := by
  apply Fast.change (((b.drop c).take (Len.const 1)).eq (Fast.const [false]))
  intro x
  have h : (j x).val < (Bridge.hinges (s x)).length := by
    rw [Bridge.hinges,List.length_ofFn]
    exact (j x).isLt
  simp only [List.drop_eq_getElem_cons h,List.take_succ_cons,List.take_zero]
  simp [Bridge.hinges]

theorem Mask.setting (b : Mask w s) (a : Idx w i) (c : Idx w j) (d : Bool) :
    E w (fun x => Search.setting (s x) (i x) d (j x)) := by
  have on := E.ite (b.test a) ((E.one w n).sub (E.clock w n)) (E.clock w n)
  have off := E.ite (b.test c) (E.one w n) (E.zero w n)
  cases d
  · simpa [Search.setting] using off
  · simpa [Search.setting] using E.ite (c.eq a) on off

theorem Source.hinge (e : Source w r) (b : Mask w s) (a : Idx w i) (c : Idx w j)
    (d l : Bool) : B w (fun x => localEquations (r x) (s x) (i x) d l (j x)) := by
  have k := c.succ
  have p := e.parent id (Fast.self w) j c
  have u := (k.localPt d l).minus c.pin
  have y := (p.localPt d l).minus c.pin
  have z := V3.scale ((E.one w n).add (k.form.inner p.form)) (y.minus u)
  have t := V3.scale (b.setting a c d) ((k.form.wedge p.form).wedge (y.plus u))
  exact z.equal t

theorem Source.links (e : Source w r) (b : Mask w s) (a : Idx w i) :
    B w (fun x => both (fun d => both (fun l =>
      every (localEquations (r x) (s x) (i x) d l)))) := by
  have h (d l : Bool) :
      B w (fun x => every (localEquations (r x) (s x) (i x) d l)) := by
    apply B.every e.width
    exact Source.hinge (w:=more w n) (n:=fun x : Mark n => n x.1)
      (r:=fun x => r x.1) (s:=fun x => s x.1) (i:=fun x => i x.1)
      (j:=fun x => x.2) (e.via Sigma.fst (outer w n)) (b.lift n) (a.lift n) (idx w n) d l
  exact ((h false false).append (h false true)).append ((h true false).append (h true true))

theorem Source.system (e : Source w r) (b : Mask w s) (a : Idx w i)
    (p : Idx w f) (q : Idx w g) (m : Mode) :
    Fast w (fun x => question (r x).data (interval (n x) ++ every normalize ++
      both (fun d => both (fun l => every (localEquations (r x) (s x) (i x) d l))) ++
      reading m (f x) (g x))) := by
  have l := e.width.add (Len.const 1)
  have nn : B w (n:=n) (fun _ => every normalize) := by
    apply B.every l
    exact Idx.norm (n := fun x : Mark (fun x => n x+1) => n x.1)
      (f:=fun x => x.2) (idx _ _)
  exact e.table.cat ((((band w n).append nn).append (e.links b a)).append (p.read q e.width m))

end Bloom.Search.Binary.Gen
