import Blooming.RealSpaceFM
import Blooming.RealSpacePath
namespace Bloom.Search.RealSpace
open Spatial
variable {n : Nat}

def plain (s : Bool) (x : Form) : Row := ⟨[],s,x⟩
def gap (r : Packet n) (x : Lift) (g : Face n) : Form :=
  (Form.of (x.den.mul (.c (.rat (r.data (.inr (.inl g))))))).sub
    (x.num.inner (normalCode r.data g))

def surface (r : Packet n) (m : Mode) (f : Face n) (x : Lift) :=
  plain false ((Form.of .z).sub (gap r x f)) ::
    (List.finRange (n+1)).map fun g =>
      plain (decide (m = .weak ∧ g ≠ f)) (gap r x g)

@[simp] theorem plain_ok (s : Bool) (x : Form) (t : Time) (v : V) :
    (plain s x).holds t v ↔ Good s (x.val t v) := by
  simp [plain,Row.holds,Row.live]
@[simp] theorem plain_bound (s : Bool) (x : Form) (k : Nat) :
    (plain s x).Bound k ↔ x.Bound k := by simp [plain,Row.Bound]

variable {r : Packet n} {D : Solid n} {x : Lift} {t : Time} {v p : V}
theorem gap_ok (rep : Represents r D) (h : x.At t v p) (g : Face n) :
    ∃ a : ℝ, 0 < a ∧ a * (gap r x g).val t v = D.offset g - dot (D.plane g) p := by
  obtain ⟨u,hu,e,z⟩ := rep.form g
  refine ⟨u / x.den.val t,div_pos hu h.1,?_⟩
  rw [gap,Form.val_sub,Form.val_of,P.val,P.val,K.val,Forms.inner_val,h.2,←e,←z]
  have hd := h.1
  change _ * (_ * fromOffset r.data g - dot (fromTable r.data g) (_ • p)) = _
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp

theorem surface_ok (rep : Represents r D) (h : x.At t v p) (m : Mode) (f : Face n) :
    Accept (surface r m f x) t v ↔ fits D m f p := by
  simp only [Accept,surface,List.forall_mem_cons,List.forall_mem_map,
    List.mem_finRange,true_implies,plain_ok,Form.val_sub,Form.val_of]
  obtain ⟨u,hu,e⟩ := gap_ok rep h f
  have a : Good false ((P.val t P.z) - (gap r x f).val t v) ↔ D.offset f ≤ dot (D.plane f) p := by
    rw [← Good.scale hu,mul_sub,e]
    simp [Good,P.z,P.val,K.val]
  have b (g : Face n) : Good (decide (m = .weak ∧ g ≠ f)) ((gap r x g).val t v) ↔
      dot (D.plane g) p ≤ D.offset g ∧
        (m = .weak → g ≠ f → dot (D.plane g) p < D.offset g) := by
    obtain ⟨c,hc,l⟩ := gap_ok rep h g
    rw [← Good.scale hc,l]
    simp [Good]
  simp only [a,b]
  constructor
  · rintro ⟨q,o⟩
    have on : D.onFace f p := ⟨fun g => (o g).1,le_antisymm (o f).1 q⟩
    exact ⟨on,fun e => ⟨on,fun g => (o g).2 e⟩⟩
  rintro ⟨on,op⟩
  exact ⟨on.2.ge,fun g => ⟨on.1 g,fun e => (op e).2 g⟩⟩

theorem surface_bound (r : Packet n) (m : Mode) (f : Face n) {k : Nat}
    (b : x.Bound k) (h : k ≤ 2) : Bound (surface r m f x) 2 := by
  have g (i : Face n) : (gap r x i).Bound 2 := by
    refine Form.Bound.up (Form.Bound.sub (.of ?_) (b.2.inner _)) h
    simpa only [P.deg,Nat.add_zero] using b.1
  simp only [Bound,surface,List.forall_mem_cons,List.forall_mem_map,
    List.mem_finRange,true_implies,plain_bound]
  exact ⟨(Form.Bound.of (k:=2) (r:=.z) (by decide)).sub (g f),g⟩

theorem surface_size (r : Packet n) (m : Mode) (f : Face n) (x : Lift) :
    (surface r m f x).length = n+2 := by simp [surface]
end Bloom.Search.RealSpace
