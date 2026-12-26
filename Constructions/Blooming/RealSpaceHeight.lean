import Blooming.RealSpaceExact
import Blooming.RadicalSign

namespace Bloom.Search.RealSpace.Budget
variable {n : Nat} {r : Packet n} {k l : Nat}

def normSq (d : Table n) (f : Face n) : ℚ :=
  let a := d (.inl (f,0))
  let b := d (.inl (f,1))
  let c := d (.inl (f,2))
  a*a+b*b+c*c

def roots (r : Packet n) := (List.finRange (n+1)).map (normSq r.data)

def Literal (r : Packet n) (q : ℚ) :=
  (∃ p, q = r.data p) ∨ (∃ i : Nat, i ≤ 512 ∧ q = i) ∨ q ∈ roots r

def Scalar (r : Packet n) (x : K) (k : Nat) :=
  x.height ≤ k ∧ x.roots ⊆ roots r ∧ ∀ q ∈ x.inputs, Literal r q

namespace Scalar
variable {x y : K}
theorem up (h : Scalar r x k) (l' : k ≤ l) : Scalar r x l := ⟨h.1.trans l',h.2⟩
theorem rat {q : ℚ} (h : Literal r q) : Scalar r (.rat q) k := by
  simp [Scalar,K.height,K.roots,K.inputs,h]
theorem zero : Scalar r (.rat 0) k := rat (.inr (.inl ⟨0,by decide,by simp⟩))
theorem one : Scalar r (.rat 1) k := rat (.inr (.inl ⟨1,by decide,by simp⟩))
theorem two : Scalar r (.rat 2) k := rat (.inr (.inl ⟨2,by decide,by simp⟩))
theorem input (p : Param n) : Scalar r (.rat (r.data p)) k := rat (.inl ⟨p,rfl⟩)
theorem radicand (f : Face n) : Scalar r (.root (normSq r.data f)) k := by
  have h : normSq r.data f ∈ roots r := List.mem_map.mpr ⟨f,List.mem_finRange _,rfl⟩
  exact ⟨Nat.zero_le _,by simpa [K.roots],by simp [K.inputs,Literal,h]⟩
theorem inv (h : Scalar r x k) : Scalar r x.inv (k+1) := ⟨Nat.succ_le_succ h.1,h.2⟩
private theorem joint (h : Scalar r x k) (g : Scalar r y k) :
    max x.height y.height + 1 ≤ k+1 ∧ (x.roots ++ y.roots) ⊆ roots r ∧
    ∀ q ∈ x.inputs ++ y.inputs, Literal r q :=
  ⟨Nat.succ_le_succ (max_le h.1 g.1),List.append_subset.mpr ⟨h.2.1,g.2.1⟩,
    List.forall_mem_append.mpr ⟨h.2.2,g.2.2⟩⟩
theorem add (h : Scalar r x k) (g : Scalar r y k) : Scalar r (.add x y) (k+1) := joint h g
theorem sub (h : Scalar r x k) (g : Scalar r y k) : Scalar r (.sub x y) (k+1) := joint h g
theorem mul (h : Scalar r x k) (g : Scalar r y k) : Scalar r (.mul x y) (k+1) := joint h g

theorem num_roots (h : Scalar r x k) : x.basis.length ≤ n+1 := by
  have le : x.basis.length ≤ (roots r).length :=
    (List.nodup_dedup _).length_le_of_subset (fun _ p => h.2.1 (List.mem_dedup.mp p))
  simpa [roots] using le

theorem depth (h : Scalar r x k) :
    x.gate.code.depth ≤ (k+1)*((n+1)*(n+1)+5*(n+1)+2) :=
  le_trans x.gate_depth (Nat.mul_le_mul (Nat.succ_le_succ h.1)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h.num_roots h.num_roots)
      (Nat.mul_le_mul_left _ h.num_roots)) _))
end Scalar

def Expr (r : Packet n) : P → Nat → Prop
  | .c x, k => Scalar r x k
  | .T, _ => True
  | .add x y, k | .sub x y, k | .mul x y, k =>
    0 < k ∧ Expr r x (k-1) ∧ Expr r y (k-1)
namespace Expr
variable {x y : P}
theorem up (h : Expr r x k) (e : k ≤ l) : Expr r x l := by
  induction x generalizing k l with
  | c a => exact Scalar.up h e
  | T => trivial
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    simp only [Expr] at h ⊢
    exact ⟨h.1.trans_le e,ha h.2.1 (by omega),hb h.2.2 (by omega)⟩

theorem z : Expr r .z k := Scalar.zero
theorem o : Expr r .o k := Scalar.one
theorem two : Expr r .two k := Scalar.two
theorem c {a : K} (h : Scalar r a k) : Expr r (.c a) k := h
theorem add (h : Expr r x k) (g : Expr r y k) : Expr r (.add x y) (k+1) :=
  ⟨Nat.zero_lt_succ _,h,g⟩
theorem sub (h : Expr r x k) (g : Expr r y k) : Expr r (.sub x y) (k+1) :=
  ⟨Nat.zero_lt_succ _,h,g⟩
theorem mul (h : Expr r x k) (g : Expr r y k) : Expr r (.mul x y) (k+1) :=
  ⟨Nat.zero_lt_succ _,h,g⟩
end Expr
end Bloom.Search.RealSpace.Budget
