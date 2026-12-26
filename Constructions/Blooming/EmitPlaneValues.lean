import Blooming.EmitPlaneBox
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Cert (Expr realRoot)
abbrev Input := Code → ℝ
abbrev read (a : Input) (f : E) := Expr.eval realRoot a f
def tripleVal (a : Input) (v : V3) : Spatial.V := (read a v.x,read a v.y,read a v.z)
def values (a : Input) (r : Row) : Form := (tripleVal a r.1,read a r.2)
def actual (a : Input) : Table := fun j => values a (table j)
def scheme (a : Input) : Data where
  E := values a e
  G := values a g
  delta := values a jump
  axis := values a pole
  κ := a .kappa
  η := a .eta
  τ := a .taper
  a := a .alpha
  p := a .p
  r := a .r
  cs := a .cs

variable (a : Input) (v w : V3) (b c : Row)
@[simp] theorem tripleScale (f : E) :
    tripleVal a (Cert.V.scale f v) = read a f • tripleVal a v := rfl
@[simp] theorem tripleAdd :
    tripleVal a (v+w) = tripleVal a v + tripleVal a w := rfl
@[simp] theorem tripleSub :
    tripleVal a (v-w) = tripleVal a v - tripleVal a w := rfl
@[simp] theorem tripleDot :
    read a (Cert.V.dot v w) = dot (tripleVal a v) (tripleVal a w) := rfl
@[simp] theorem tripleCross :
    tripleVal a (Cert.V.cross v w) = cross (tripleVal a v) (tripleVal a w) := rfl
@[simp] theorem valuesAct (f : E) :
    values a (act f b) = read a f • values a b := rfl
@[simp] theorem valuesAdd :
    values a (b+c) = values a b + values a c := rfl
@[simp] theorem valuesSub :
    values a (b-c) = values a b - values a c := rfl
@[simp] theorem read_k (j : Code) : read a (k j) = a j := rfl
@[simp] theorem read_add (u v : E) : read a (u+v) = read a u + read a v := rfl
@[simp] theorem read_sub (u v : E) : read a (u-v) = read a u - read a v := rfl
@[simp] theorem read_mul (u v : E) : read a (u*v) = read a u * read a v := rfl
@[simp] theorem read_div (u v : E) : read a (u/v) = read a u / read a v := rfl
@[simp] theorem read_neg (u : E) : read a (-u) = -read a u := rfl
@[simp] theorem read_num (n : ℕ) :
    read a (OfNat.ofNat n) = (n:ℝ) := by
  change (((n:ℤ)):ℝ) = _
  exact Int.cast_natCast _
@[simp] theorem read_zero : read a 0 = 0 := by change ((0:ℤ):ℝ) = _; exact Int.cast_zero
@[simp] theorem read_one : read a 1 = 1 := by change ((1:ℤ):ℝ) = _; exact Int.cast_one
@[simp] theorem read_ofNat (j : ℕ) [j.AtLeastTwo] :
    read a (OfNat.ofNat j) = (OfNat.ofNat j:ℝ) := by
  change (((j:ℤ)):ℝ) = _
  exact Int.cast_natCast _
@[simp] theorem valuesU : values a U = up := by
  simp [values,U,tripleVal,up]

theorem values_modified (z : a .frac = a .taper / a .kappa) (m : Move) :
    values a (changeTo m) = modified (scheme a) (actual a) m := by
  cases m <;> simp [changeTo,modified,scheme,actual,table,z]

theorem values_pivot (z : a .frac = a .taper / a .kappa) (L : List Key) (j : Key) :
    values a (pivot L j) = normal (scheme a) (actual a) L j := by
  unfold pivot normal
  cases pick L j with
  | none => rfl
  | some m => exact values_modified _ z m

theorem positive (h : Cert.Brackets zone a) (z : a .frac = a .taper / a .kappa)
    (l : Laws (scheme a) (actual a)) {x y v w : Key} (nodup : [x,y,v,w].Nodup)
    (ok : check x y v w = true) :
    0 < d3 (actual a x) (actual a y) (actual a v) *
      d4 (actual a x) (actual a y) (actual a v) (actual a w) := by
  apply test l nodup
  simp only [← values_pivot a z]
  exact Expr.pos realRoot h ok

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
