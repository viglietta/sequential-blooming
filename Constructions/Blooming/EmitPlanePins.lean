import Blooming.EmitPlaneVertices

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord ratWord_represents)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionF.SignedRationalField (ratAdd_polyTime ratSub_polyTime ratMul_polyTime)
open SectionF.SupportingPlaneProgram (Represents)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Target (PointQ)
noncomputable section
variable {X Y : Type} {w : X → Word} {v : Y → Word} {a b : X → ℚ} {n : X → Nat}

variable {r : ∀ x, Planes (n x)} {f g : ∀ x, Face (n x)}
    {t : ∀ x, Triple (n x)} {u z : X → PointQ}

variable {i : ∀ x, Fin (n x + 16)}

theorem same (a : Named w f) (b : Named w g) :
    Bit w (fun x => decide (f x = g x)) := by
  apply Fast.change (a.eq b)
  intro x
  have h : (number (f x)).val = (number (g x)).val ↔ f x = g x :=
    ⟨fun u => by simpa using congrArg face (Fin.ext u : number (f x) = number (g x)),
      fun u => by rw [u]⟩
  simp [rep,h]

theorem touches (a : Named w f) (s : Cursor w t) :
    Bit w (fun x => decide (f x ∈ corners (t x))) := by
  have p := (same a s.fst).branch (Bit.const true)
    ((same a s.snd).branch (Bit.const true) (same a s.thd))
  apply Fast.change p
  intro x
  simp only [decide_eq_true_eq,corners,List.mem_cons,List.not_mem_nil,or_false]
  split <;> simp_all
  split <;> simp_all

theorem child {i : ∀ x, Fin (n x + 16)} (b : Len w (fun x => (i x).val)) :
    Named w (fun x => some (readIdx (i x))) :=
  (b.add (Len.const 1)).change fun _ => by simp [Raw.child_label]

theorem occurs (d : Len w n) (a : Len w (fun x => (i x).val)) (s : Cursor w t) :
    Bit w (fun x => decide (readIdx (i x) ∈ incident (t x))) := by
  have h := (touches (child (i:=i) a) s).branch (touches (parent_time d a) s) (Bit.const false)
  apply Fast.change h
  intro x
  simp only [decide_eq_true_eq,incident_iff]
  split <;> simp_all

def printHit {m : Nat} (r : Planes m) (k : Fin (m+16)) (u : Triple m) :=
  if readIdx k ∈ incident u then pairWords (Target.point (r.point u)) [] else []

theorem select {m : Nat} (p : Planes m) (j : Fin (m+16)) (xs : List (Triple m)) :
    firstWord (xs.flatMap (printHit p j) ++ pairWords
      (Target.point (p.point (Pattern.H,Pattern.H,Pattern.H))) []) =
    Target.point (p.point ((xs.find? (fun t => decide (readIdx j ∈ incident t))).getD
      (Pattern.H,Pattern.H,Pattern.H))) := by
  induction xs with
  | nil => exact firstWord_pair _ _
  | cons a l ih =>
    rw [List.flatMap_cons,printHit,List.find?_cons]
    by_cases h : readIdx j ∈ incident a <;> simp only [h,ite_true,ite_false,decide_true,decide_false]
    · rw [List.append_assoc]
      have pair (x y : Word) : pairWords x [] ++ y = pairWords x y := by
        simp [pairWords,List.append_assoc]
      rw [pair,firstWord_pair]
      rfl
    exact ih

theorem Source.pin (s : Source w r) (a : Len w (fun x => (i x).val)) :
    Fast w (fun x => Target.point ((r x).raw.pin (i x))) := by
  have h : Local w (fun x => printHit (r x) (i x)) := by
    intro Y v e hx y j
    have a' := a.via e hx
    have u := s.via e hx
    apply Fast.change ((occurs (i:=fun z => i (e z)) u.size a' j).branch
      ((u.meet j).print.pair (Fast.const [])) (Fast.const []))
    intro z
    simp only [decide_eq_true_eq,printHit]
  have b := Named.base (w:=w) n
  have d := s.meet (t:=fun _ => (Pattern.H,Pattern.H,Pattern.H)) ⟨b,b,b⟩
  apply Fast.change (((sweep_time (bdy:=fun x => printHit (r x) (i x)) s.size h).cat (d.print.pair (Fast.const []))).call firstWord_polyTime)
  exact fun _ => select _ _ _

end
end Bloom.Plan.EmitPlane
