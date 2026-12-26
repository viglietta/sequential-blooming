import Blooming.CompactTable

namespace Bloom.Compact
open Logic (Word Reg Pair Low Test State Graph encode read pairs)
open Digits (Column)
open SingleCut.Marked (valid)
variable {m n : Nat}

theorem match_value (w : Board m n) (i : Fin (m+2)) :
    Column.value (bits w) (agreement i) =
    SignedLocal.agreement (read w.X i) (read w.Y i) (bits w (R i)) (bits w (H i)) := by
  simp only [agreement,Column.value,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,SignedLocal.agreement,Compact.X,Compact.Y,Logic.read,bits,Sum.elim_inl,Sum.elim_inr]
  omega

theorem field_value (w : Board m n) :
    Column.value (bits w) (top m n) =
      SignedLocal.high (List.finRange (m+2)) (fun i => bits w (R i)) (w.aux (spare m n)) := by
  simp only [Column.value,top,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
    SignedLocal.high]
  rw [Nat.add_comm]
  rfl

theorem close (x y : Node m) :
    SignedLocal.Close (List.finRange (m+2)) x y ↔ x = y ∨ Logic.Flip x y :=
  SignedLocal.close_iff _ List.mem_finRange (List.nodup_finRange _) x y

variable (G : Net m) (a b : Word m)

theorem decode (w : Board m G.length) (hit : Logic.ell (test G a b) w = (test G a b).T) :
    w.X = encode (read w.X) ∧ w.Y = encode (read w.Y) ∧ adjacent G a b (read w.X) (read w.Y) := by
  obtain ⟨u,v,z,h⟩ := (exact_sum G a b w).mp hit
  obtain ⟨hx,x⟩ := side_sound G a b X A _ u
  obtain ⟨hy,y⟩ := side_sound G a b Y B _ v
  refine ⟨hx,hy,x,y,(close ..).mp ⟨fun i => bits w (R i),fun i => bits w (H i),
    w.aux (spare m G.length),fun i _ => (match_value w i).symm.trans (z i),?_⟩⟩
  rw [← field_value,List.length_finRange]
  exact h

def combine (x y : Node m) (r h : Word (m+2)) (f : Bool) : Aux m G.length → Bool :=
  Sum.elim (solution G a b x) (Sum.elim (solution G a b y)
    (Sum.elim (fun p => if p.2 then h p.1 else r p.1) (fun _ => f)))

theorem build (x y : Node m) (r h : Word (m+2)) (f z : Bool)
    (vx : Valid G a b x) (vy : Valid G a b y)
    (agree : ∀ i, SignedLocal.agreement (x i) (y i) (r i) (h i) = 3)
    (hi : SignedLocal.high (List.finRange (m+2)) r f = m+2) :
    Logic.ell (test G a b) ⟨encode x,encode y,combine G a b x y r h f,z⟩ =
      (test G a b).T := by
  let w : Board m G.length := ⟨encode x,encode y,combine G a b x y r h f,z⟩
  refine (exact_sum G a b w).mpr ⟨side_complete G a b X A _ x vx rfl rfl,
    side_complete G a b Y B _ y vy rfl rfl,?_,?_⟩
  · intro i
    rw [match_value]
    change SignedLocal.agreement (read (encode x) i) (read (encode y) i) (r i) (h i) = 3
    rw [Digits.read_encode,Digits.read_encode,agree]
  rw [field_value]
  exact hi

theorem witness (x y : Node m) (adj : adjacent G a b x y) (z : Bool) :
    ∃ aux, Logic.ell (test G a b) ⟨encode x,encode y,aux,z⟩ = (test G a b).T := by
  obtain ⟨r,h,f,p,q⟩ := (close x y).mpr adj.2.2
  rw [List.length_finRange] at q
  exact ⟨_,build G a b x y r h f z adj.1 adj.2.1 (fun i => p i (List.mem_finRange _)) q⟩

theorem positive : 1 ≤ (test G a b).T := by
  change 1 ≤ Column.numeral Column.digit (low G a b ++ [top m G.length])
  induction low G a b with
  | nil => simp [Column.numeral,top]
  | cons c cs ih =>
    rw [List.cons_append,Column.numeral]
    omega

theorem graph (ha : valid G a) (hb : valid G b) :
    Graph (test G a b) (adjacent G a b) (start a) (stop b) := by
  have hs := valid_start G a b ha
  have ht := valid_stop G a b hb
  have src : adjacent G a b (start a) (start a) := ⟨hs,hs,.inl rfl⟩
  obtain ⟨aux,h⟩ := witness G a b _ _ src false
  exact ⟨positive G a b,h ▸ Logic.ell_le (test G a b)
      ⟨encode (start a),encode (start a),aux,false⟩,
    symmetric G a b,src,⟨ht,ht,.inl rfl⟩,rfl,rfl,
    fun e v => is_start e.1 v,fun e v => is_stop e.2.1 v,decode G a b,
    fun h => witness G a b _ _ h false⟩

end Bloom.Compact
