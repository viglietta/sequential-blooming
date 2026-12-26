import BloomRecord
import Blooming.SearchSource

namespace Bloom.Target.Syntax
open Search Search.Binary Search.Binary.Gen

set_option maxRecDepth 4000

def countN (w : Word) := min (number w).1 w.length
def countV (w : Word) := min (number (number w).2).1 w.length
def body (w : Word) := (number (number w).2).2
def payload (w : Word) := skip (countV w) (body w)

def readPoint (w : Word) : PointQ :=
  ((Binary.scalar w).1,(Binary.scalar (Binary.scalar w).2).1,
    (Binary.scalar (Binary.scalar (Binary.scalar w).2).2).1)

def vertices (k : Nat) (w : Word) : List PointQ :=
  (List.finRange k).map (fun i => readPoint (skip i.val w))

theorem points_ok (xs : List PointQ) (t : Word) :
    vertices xs.length (xs.flatMap point ++ t) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    unfold vertices at ih ⊢
    simp only [List.length_cons,List.finRange_succ,List.map_cons,List.map_map,List.flatMap_cons,
      Function.comp_def,Fin.val_zero,Fin.val_succ,skip,point,List.append_assoc,scalar_read] at ih ⊢
    rw [ih]
    simp only [readPoint,scalar_read]

structure Fields where
  n : Nat
  raw : Raw n
  vs : List PointQ

def table {n : Nat} (a : Raw n) :=
  (List.finRange (n+1)).flatMap (fun f => faceWord (a.planes f)) ++
    (List.finRange n).flatMap (fun j => hingeWord (a.joints j))

def Fields.word (d : Fields) : Word :=
  natural d.n ++ (natural d.vs.length ++ (d.vs.flatMap point ++ table d.raw))

def fields (x : Record) : Fields := ⟨x.n,extract x.packet,x.vertices⟩

theorem fields_word (x : Record) : (fields x).word = x.word := by
  simp only [fields,Fields.word,Record.word,code,table,List.append_assoc]
  rfl

def decode (w : Word) : Fields :=
  ⟨countN w,parseTail (countN w) (payload w),vertices (countV w) (body w)⟩

private theorem size {n : Nat} (p : Packet n) : n ≤ (tail p).length := by
  have aux (js : List (Fin n)) :
      js.length ≤ (js.flatMap (fun j => hingeWord ((extract p).joints j))).length := by
    induction js with
    | nil => exact Nat.le_refl 0
    | cons j js ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      have h : 0 < (hingeWord ((extract p).joints j)).length := by
        simp only [hingeWord,natural,List.length_append,List.length_cons,List.length_replicate]
        omega
      omega
  have l := aux (List.finRange n)
  rw [List.length_finRange] at l
  unfold tail
  rw [List.length_append]
  omega

theorem decode_word (x : Record) : decode x.word = fields x := by
  have h : x.word = natural x.n ++ (natural x.vertices.length ++
      (x.vertices.flatMap point ++ tail x.packet)) := (fields_word x).symm
  have a : x.n ≤ x.word.length := by
    have e := size x.packet
    rw [h]
    simp only [List.length_append]
    omega
  have b : x.vertices.length ≤ x.word.length := by
    have e := point_size x.vertices
    rw [h]
    simp only [List.length_append]
    omega
  have r := congrArg number h
  rw [number_read] at r
  have cn : countN x.word = x.n := by simp only [countN,r,min_eq_left a]
  unfold decode
  rw [cn]
  simp only [payload,countV,body,r,number_read,min_eq_left b,
    skip_read,parseTail_ok,points_ok,fields]

private theorem tree_eq {n : Nat} (a b : Tree n) (h : a.parent = b.parent) : a = b := by
  have q : a.path = b.path := by
    funext f
    apply a.visit (P := fun g => a.path g = b.path g)
    · rw [a.root,b.root]
    intro i ih
    rw [a.step,b.step,ih,h]
  cases a
  cases b
  cases h
  cases q
  rfl

private theorem packet_eq {n : Nat} (a b : Packet n) (h : extract a = extract b) : a = b := by
  have d := congrArg Raw.data h
  rw [data_extract,data_extract] at d
  have t := tree_eq a.tree b.tree (congrArg Raw.parent h)
  cases a
  cases b
  cases d
  cases t
  rfl

theorem fields_injective : Function.Injective fields := by
  rintro ⟨m,p,x⟩ ⟨n,q,y⟩ h
  simp only [fields,Fields.mk.injEq] at h
  obtain ⟨rfl,h,rfl⟩ := h
  rw [packet_eq p q (eq_of_heq h)]

end Bloom.Target.Syntax

namespace Bloom.Target
theorem Record.word_injective : Function.Injective Record.word := by
  intro x y h
  apply Syntax.fields_injective
  rw [← Syntax.decode_word,← Syntax.decode_word,h]
end Bloom.Target
