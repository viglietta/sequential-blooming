import Bloom.CertSingle

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Hull

open V

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem adjust {P : V K → Prop} {a : K} {x u : V K} (hu : Hull P u)
    (h : a = 0 ∨ Hull P x) : ∃ y, Hull P y ∧ scale a x = scale a y := by
  rcases h with h | h
  · exact ⟨u,hu,by simp only [h,scale,Semiring.zero_mul]⟩
  · exact ⟨x,h,rfl⟩

theorem section_lower {P Q : V K → Prop} {n u : V K} {r : K}
    (h : Hull P u)
    (bound : ∀ p, P p → r ≤ dot n p ∧ (r = dot n p → Hull Q p)) :
    r ≤ dot n u ∧ (r = dot n u → Hull Q u) := by
  induction h with
  | point h => exact bound _ h
  | @mix a b c p q z ha hb hc tot _ _ _ ix iy iz =>
    rw [Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
    have bnd := Weight.support ha hb hc tot ix.1 iy.1 iz.1
    refine ⟨bnd.1,?_⟩
    intro e
    obtain ⟨h1,h2,h3⟩ := bnd.2 e
    have u1 := h1.imp_right ix.2
    have u2 := h2.imp_right iy.2
    have u3 := h3.imp_right iz.2
    have ex : ∃ t, Hull Q t := by
      rcases u1 with h1 | h1
      · rcases u2 with h2 | h2
        · exact ⟨z,u3.resolve_left (by grind)⟩
        · exact ⟨q,h2⟩
      · exact ⟨p,h1⟩
    obtain ⟨t,ht⟩ := ex
    obtain ⟨_,hp,hp'⟩ := adjust ht u1
    obtain ⟨_,hq,hq'⟩ := adjust ht u2
    obtain ⟨_,hz,hz'⟩ := adjust ht u3
    rw [hp',hq',hz']
    exact .mix ha hb hc tot hp hq hz

theorem section_upper {P Q : V K → Prop} {n u : V K} {r : K}
    (h : Hull P u)
    (bound : ∀ p, P p → dot n p ≤ r ∧ (dot n p = r → Hull Q p)) :
    dot n u ≤ r ∧ (dot n u = r → Hull Q u) := by
  have eq (p : V K) : dot (scale (-1) n) p = - dot n p := by
    simp only [dot,scale]
    grind
  have h' : ∀ p, P p → -r ≤ dot (scale (-1) n) p ∧ (-r = dot (scale (-1) n) p → Hull Q p) := by
    intro p hp
    rw [eq]
    obtain ⟨l,b⟩ := bound _ hp
    grind
  have hs := section_lower h h'
  rw [eq] at hs
  grind

end Hull
namespace Ref.Sweep.Leaf

open V

def genuine (l : Leaf) (p : Corner) :=
  !(l.exempt p.tag) || p.tag.any (fun i => i ∈ l.common)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem no_double :
    leaves.all (fun l => l.moving.all l.genuine || l.fixed.all l.genuine) = true := by decide +kernel

def material (sqrt : Root K) (vals : Param → K) (l : Leaf) :=
  Hull fun q => ∃ i ∈ l.common, Expr.point sqrt vals (node i) = q

variable (sqrt : Root K) {vals : Param → K}

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem exact_tag {l : Leaf} {p : Corner} (hp : TrueTag sqrt vals p)
    (g : l.genuine p = true) (h : l.exempt p.tag = true) :
    l.material sqrt vals (Expr.point sqrt vals p.point) := by
  unfold genuine at g
  rw [h] at g
  cases e : p.tag with
  | none => simp [e] at g
  | some i =>
    have hi : i ∈ l.common := by simpa [e] using g
    exact .point ⟨i,hi,(hp i e).symm⟩

theorem shared (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals l.finish)
    {q : V K} (hp : l.body sqrt vals z q) (hq : l.obstacle sqrt vals q) :
    l.material sqrt vals q := by
  have hm := swept sqrt params mem lo hi hp
  let n := l.axis sqrt vals
  have strict := (signs sqrt params mem).2.2
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp no_double l mem) with left | right
  · refine (Hull.section_lower (r:=dot n q) (n:=n) hm ?_).2 rfl
    rintro _ ⟨p,e,rfl⟩
    refine ⟨Hull.ceiling hq ?_,?_⟩
    · rintro _ ⟨r,f,rfl⟩
      exact comparison sqrt params mem e f
    · intro eq
      apply exact_tag sqrt (retained sqrt params e) (List.all_eq_true.mp left p e)
      by_cases h : l.exempt p.tag = true
      · exact h
      · have lt : dot n q < l.projection sqrt vals p := by
          apply Hull.upper hq
          rintro _ ⟨r,f,rfl⟩
          exact strict p e r f (fun t => h t.1)
        exact False.elim (lt_irrefl (eq ▸ lt))
  · refine (Hull.section_upper (r:=dot n q) (n:=n) hq ?_).2 rfl
    rintro _ ⟨p,e,rfl⟩
    by_cases h : l.exempt p.tag = true
    · refine ⟨?_,fun _ => exact_tag sqrt (frame sqrt params _ _ _ e)
        (List.all_eq_true.mp right p e) h⟩
      refine (Hull.section_lower (Q:=fun _ => True) (n:=n) hm ?_).1
      rintro _ ⟨r,f,rfl⟩
      exact ⟨comparison sqrt params mem f e,fun _ => .point trivial⟩
    · have lt : l.projection sqrt vals p < dot n q := by
        apply Hull.lower hm
        rintro _ ⟨r,f,rfl⟩
        exact strict r f p e (fun t => h t.2)
      exact ⟨le_of_lt lt,fun eq => False.elim (lt_irrefl (eq ▸ lt))⟩

end Ref.Sweep.Leaf
end Bloom.Cert
