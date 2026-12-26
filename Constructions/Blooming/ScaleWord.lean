import Blooming.DilateBase
import Blooming.ScaleWordRead

namespace Bloom.Dilate
open Search.Binary Search.Binary.Gen Plan.EmitPlane
open ConvexUnfolding.SectionE.RegisteredPairMaps
open Complexity (PolyTime pairWords)
noncomputable section
variable {X : Type} {w v : X → Word} {n : X → Nat} {d : ∀ x, Target.Drawing (n x)}
    {s : X → ℚ}

private theorem vertices (h : Fast w (fun x => (d x).word)) (q : Q w s) :
    Fast w (fun x => ((d x).vertices.map (point (s x))).flatMap Target.point) := by
  let a x := (d x).vertices.length
  obtain ⟨p,r,t⟩ := vertex_q (d:=fun z : Mark a => d z.1) (h.lift a)
    (fun z => z.2) (idx w a)
  have m := q.via Sigma.fst (outer w a)
  apply Fast.change (loop (vertex_count h)
    ((((m.mul p).print).cat (m.mul r).print).cat (m.mul t).print))
  intro x
  have e : (List.finRange (a x)).map (d x).vertices.get = (d x).vertices := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  have b := congrArg (fun l => l.flatMap (Target.point ∘ point (s x))) e
  simp only [List.flatMap_map] at b ⊢
  exact b

private theorem triple_read_q (h : Fast w v) (i : Fin 3) :
    Q w (fun x => (readMany scalar 3 (v x)).1 i) := by
  have b : Shrink (fun t => (scalar t).2) := ⟨(Fast.self id).after.done,after_small⟩
  apply Fast.change (read_q (h.iter b (Len.const i.val)))
  intro x
  simp only [fetch]

private theorem triple_print {v : X → Tuple} (h : ∀ i, Q w (fun x => v x i)) :
    Fast w (fun x => triple (v x)) := by
  apply Fast.change ((((h 0).print).cat (h 1).print).cat (h 2).print)
  intro x
  simp only [triple,List.finRange_succ,List.finRange_zero,List.flatMap_cons,List.flatMap_nil,
    List.map_nil,List.map_cons,List.append_nil,List.append_assoc]
  rfl

private theorem face (h : Fast w (fun x => (d x).word)) (q : Q w s)
    (f : ∀ x, Search.Face (n x)) (l : Len w (fun x => (f x).val)) :
    Fast w (fun x => faceWord ((extract (packet (s x) (d x).packet)).planes (f x))) := by
  have b := (raw h).iter face_shrink l
  have r (i : Fin 3) : Q w (fun x => ((extract (d x).packet).planes (f x)).1 i) := by
    apply Fast.change (triple_read_q b i)
    intro x
    dsimp only
    rw [← parseTail_ok,plane]
    rfl
  have t : Q w (fun x => ((extract (d x).packet).planes (f x)).2) := by
    apply Fast.change (read_q b.after.after.after)
    intro x
    dsimp only
    rw [← parseTail_ok,plane]
    simp only [readFace,remaining]
    rfl
  exact (triple_print (v:=fun x => ((extract (d x).packet).planes (f x)).1) r).cat
    (q.mul t).print

private theorem joint (h : Fast w (fun x => (d x).word)) (q : Q w s)
    (f : ∀ x, Fin (n x)) (l : Len w (fun x => (f x).val)) :
    Fast w (fun x => hingeWord ((extract (packet (s x) (d x).packet)).joints (f x))) := by
  have k := hinge_count h
  have b := ((raw h).iter face_shrink (k.add (Len.const 1))).iter hinge_shrink l
  have t : Len w (fun x => ((extract (d x).packet).joints (f x)).1.val) := by
    apply Fast.change (b.capped k)
    intro x
    dsimp only
    rw [← parseTail_ok,hinge]
    rfl
  have r (i : Fin 3) : Q w (fun x => ((extract (d x).packet).joints (f x)).2 i) := by
    apply Fast.change (triple_read_q b.numTail i)
    intro x
    dsimp only
    rw [← parseTail_ok,hinge]
    rfl
  exact (number_time t).cat (triple_print
    (v:=fun x i => s x * ((extract (d x).packet).joints (f x)).2 i) (fun i => q.mul (r i)))

theorem scale_time (h : Fast w (fun x => (d x).word)) (q : Q w s) :
    Fast w (fun x => Target.code (packet (s x) (d x).packet)
      ((d x).vertices.map (point (s x)))) := by
  have k := hinge_count h
  let a x := n x + 1
  have u := loop (k.add (Len.const 1)) (face (d:=fun z : Mark a => d z.1)
    (h.lift a) (q.via Sigma.fst (outer w a)) (fun z => z.2) (idx w a))
  have t := loop k (joint (d:=fun z : Mark n => d z.1)
    (h.lift n) (q.via Sigma.fst (outer w n)) (fun z => z.2) (idx w n))
  apply Fast.change (((((number_time k).cat (number_time (vertex_count h))).cat
    (vertices h q)).cat u).cat t)
  intro x
  simp only [Target.code,List.length_map]
  rfl

theorem scale_machine :
    ∃ f : Word → Word, PolyTime f ∧ ∀ {k : Nat} (a : Target.Drawing k) (z : ℚ),
      f (pairWords a.word (Target.scalar z)) =
        Target.code (packet z a.packet) (a.vertices.map (point z)) := by
  let A := Σ k : Nat, Target.Drawing k × ℚ
  let u (x : A) := pairWords x.2.1.word (Target.scalar x.2.2)
  have h : Fast u (fun x => x.2.1.word) := ⟨_,firstWord_polyTime,fun _ => firstWord_pair _ _⟩
  have q : Q u (fun x => x.2.2) := by
    have v : Fast u (fun x => Target.scalar x.2.2) :=
      ⟨_,secondWord_polyTime,fun _ => secondWord_pair _ _⟩
    apply Fast.change (read_q v)
    intro x
    dsimp only
    have eq := scalar_read x.2.2 []
    rw [List.append_nil] at eq
    rw [eq]
  obtain ⟨f,t,e⟩ := scale_time (d:=fun x : A => x.2.1) h q
  exact ⟨f,t,fun {k} a z => e ⟨k,a,z⟩⟩

end
end Bloom.Dilate
