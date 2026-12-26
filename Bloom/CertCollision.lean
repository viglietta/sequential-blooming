import Bloom.CertExpr

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

open V

variable {I : Type}

namespace Expr

def crosses (b : I → Box) (a : Row (Expr I)) : Bool :=
  positive b a.u && positive b a.v && a.edges.all fun e => positive b (a.inside e.1 e.2)

def pierces (b : I → Box) (a : Window (Expr I)) (lo hi : Int) : Bool :=
  crosses b a.row && positive b (a.result - (a.row.u+a.row.v)*integer lo) &&
    positive b ((a.row.u+a.row.v)*integer hi - a.result)

variable {b : I → Box} {t : I → K}

theorem crossing (s : Root K) (h : Brackets b t) {a : Row (Expr I)}
    (ok : crosses b a = true) : (row s t a).Transverse := by
  simp only [crosses, Bool.and_eq_true, List.all_eq_true] at ok
  let x := row s t a
  have hu : 0 < x.u := pos s h ok.1.1
  have hv : 0 < x.v := pos s h ok.1.2
  refine ⟨hv,?_,center_seg hu hv _ _,Row.hit_plane _ hu hv,?_⟩
  · have eq : dot x.N (x.y-x.p) = -x.u := by
      simp only [Row.u,dot,sub_eq]
      grind
    change dot x.N (x.y-x.p) < 0
    rw [eq]
    grind
  · intro e he
    rw [edges] at he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    have p : 0 < dot (cross x.N (point s t d.2 - point s t d.1))
        (x.numerator (point s t d.1)) := pos s h (ok.2 d hd)
    rw [Row.num_hit x hu hv] at p
    apply (mul_lt_mul_iff_of_pos_left (center_pos hu hv)).mp
    rw [Semiring.mul_zero]
    exact p

theorem piercing (s : Root K) (h : Brackets b t) {a : Window (Expr I)}
    {lo hi : Int} (ok : pierces b a lo hi = true) :
    (window s t a).row.Transverse ∧ (lo : K) < (window s t a).radial ∧
      (window s t a).radial < (hi : K) := by
  simp only [pierces, Bool.and_eq_true] at ok
  refine ⟨crossing s h ok.1.1,?_⟩
  have p := ok.1.1
  simp only [crosses, Bool.and_eq_true] at p
  let x := window s t a
  have hu : 0 < x.row.u := pos s h p.1.1
  have hv : 0 < x.row.v := pos s h p.1.2
  have hl : 0 < x.result - (x.row.u+x.row.v)*(lo:K) := pos s h ok.1.2
  have hh : 0 < (x.row.u+x.row.v)*(hi:K) - x.result := pos s h ok.2
  have eq : x.result = (x.row.u+x.row.v) * x.radial := by
    unfold Window.result Window.radial
    rw [Row.num_hit x.row hu hv, Semiring.left_distrib]
  rw [eq] at hl hh
  exact ⟨(mul_lt_mul_iff_of_pos_left (center_pos hu hv)).mp (OrderedAdd.sub_pos_iff.mp hl),
    (mul_lt_mul_iff_of_pos_left (center_pos hu hv)).mp (OrderedAdd.sub_pos_iff.mp hh)⟩

end Expr
end Bloom.Cert
