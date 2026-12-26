import Blooming.CompactWitness
import Bloom.LogicScale

namespace Bloom.Compact
open Logic (Word Reg Pair Low Test State encode read pairs)
open Digits (Column pairs_nodup mem_pair)
variable {m n : Nat}

set_option synthInstance.maxSize 1024 in
instance auxEq (m n : Nat) : DecidableEq (Aux m n) := inferInstance

abbrev Site (m n : Nat) := Low (m+2) (Aux m n)
abbrev Board (m n : Nat) := State (m+2) (Aux m n)

private theorem sum_nd {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.map Sum.inl ++ ys.map Sum.inr).Nodup := by
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (hx.imp (fun h e => h (Sum.inl.inj e))),
    List.pairwise_map.mpr (hy.imp (fun h e => h (Sum.inr.inj e))),?_⟩
  intro i hi j hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
  intro e
  contradiction

def sideBits (m n : Nat) : List (Side m n) :=
  (pairs n).map Sum.inl ++ ((pairs m).map Sum.inl ++ [()].map Sum.inr).map Sum.inr
def more (m n : Nat) : List (Aux m n) :=
  (sideBits m n).map Sum.inl ++ ((sideBits m n).map Sum.inl ++
    ((pairs (m+2)).map Sum.inl ++ [()].map Sum.inr).map Sum.inr).map Sum.inr
def all (m n : Nat) : List (Site m n) :=
  (pairs (m+2)).map Sum.inl ++
    ((pairs (m+2)).map Sum.inl ++ (more m n).map Sum.inr).map Sum.inr

theorem side_mem (i : Side m n) : i ∈ sideBits m n := by
  rcases i with _|(_|⟨⟩) <;> simp [sideBits,mem_pair]
theorem side_nd (m n : Nat) : (sideBits m n).Nodup :=
  sum_nd (pairs_nodup _) (sum_nd (pairs_nodup _) (by simp))
theorem more_mem (i : Aux m n) : i ∈ more m n := by
  rcases i with _|(_|(_|⟨⟩)) <;> simp [more,side_mem,mem_pair]
theorem more_nd (m n : Nat) : (more m n).Nodup :=
  sum_nd (side_nd _ _) (sum_nd (side_nd _ _) (sum_nd (pairs_nodup _) (by simp)))
theorem all_mem (i : Site m n) : i ∈ all m n := by
  rcases i with _|(_|_) <;> simp [all,more_mem,mem_pair]
theorem all_nd (m n : Nat) : (all m n).Nodup :=
  sum_nd (pairs_nodup _) (sum_nd (pairs_nodup _) (more_nd _ _))

def bits (w : Board m n) : Site m n → Bool := Sum.elim w.X (Sum.elim w.Y w.aux)
def X (i : Pair (m+2)) : Site m n := .inl i
def Y (i : Pair (m+2)) : Site m n := .inr (.inl i)
def A (i : Side m n) : Site m n := .inr (.inr (.inl i))
def B (i : Side m n) : Site m n := .inr (.inr (.inr (.inl i)))
def R (i : Fin (m+2)) : Site m n := .inr (.inr (.inr (.inr (.inl (i,false)))))
def H (i : Fin (m+2)) : Site m n := .inr (.inr (.inr (.inr (.inl (i,true)))))
def spare (m n : Nat) : Aux m n := .inr (.inr (.inr ()))
def F (m n : Nat) : Site m n := .inr (.inr (spare m n))

def agreement (i : Fin (m+2)) : Column (Site m n) :=
  ⟨[X (i,true),Y (i,true),R i,H i,H i],3⟩
def top (m n : Nat) : Column (Site m n) :=
  ⟨F m n :: (List.finRange (m+2)).map R,m+2⟩

variable (G : Net m) (a b : Word m)
def low : Column.Table (Site m G.length) :=
  side G a b X A ++ side G a b Y B ++ (List.finRange (m+2)).map agreement
def table := low G a b ++ [top m G.length]

theorem low_length : (low G a b).length = 7*m+2*G.length+8 := by
  rw [low,List.length_append,List.length_append,List.length_map,List.length_finRange,
    side_length,side_length]
  omega

theorem low_safe : Safe (low G a b) := by
  intro c h
  rcases List.mem_append.mp h with j|k
  · rcases List.mem_append.mp j with x|y
    · exact side_safe G a b X A c x
    exact side_safe G a b Y B c y
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
  simp [agreement]

def test : Test (m+2) (Aux m G.length) :=
  ⟨Column.coeff (table G a b),more m G.length,more_mem,more_nd _ _,
   Column.numeral Column.digit (table G a b),first m,second m⟩

theorem count :
    4*(m+2) + (test G a b).as.length + 1 = 10*m + 4*G.length + 16 := by
  change 4*(m+2) + (more m G.length).length + 1 = _
  simp [more,sideBits,Digits.pairs_length]
  omega

theorem decimal (w : Board m G.length) :
    Logic.ell (test G a b) w = Column.numeral (Column.value (bits w)) (table G a b) := by
  rw [← Column.dot (all m G.length) (bits w) _ (all_nd ..) all_mem]
  simp only [Column.total,all,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,bits,Logic.ell,Logic.sumBits,test,Nat.add_assoc]
  rfl

theorem carry {α : Type} (u : α → Bool) (cs : Column.Table α) (c : Column α)
    (h : Safe cs) :
    Column.numeral (Column.value u) (cs ++ [c]) =
      Column.numeral Column.digit (cs ++ [c]) ↔ Hits u cs ∧ Column.value u c = c.digit := by
  induction cs with
  | nil => simp [Column.numeral,Hits]
  | cons d ds ih =>
    have ⟨p,q⟩ := h d List.mem_cons_self
    have k := Column.value_bound u d
    have hs : Safe ds := fun z m => h z (List.mem_cons_of_mem _ m)
    have next : Hits u (d::ds) ↔ Column.value u d = d.digit ∧ Hits u ds := by
      simp [Hits]
    rw [List.cons_append,Column.numeral,Column.numeral,next,and_assoc,← ih hs]
    omega

theorem exact_sum (w : Board m G.length) :
    Logic.ell (test G a b) w = (test G a b).T ↔
      Hits (bits w) (side G a b X A) ∧ Hits (bits w) (side G a b Y B) ∧
      (∀ i, Column.value (bits w) (agreement i) = 3) ∧
      Column.value (bits w) (top m G.length) = m+2 := by
  rw [decimal]
  change Column.numeral (Column.value (bits w)) _ = Column.numeral Column.digit (table G a b) ↔ _
  rw [table,carry _ _ _ (low_safe G a b), low,hits_append,hits_append,hits_map,and_assoc,and_assoc]
  rfl

end Bloom.Compact
