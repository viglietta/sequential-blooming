import Blooming.RealSpaceFaces

namespace Bloom.Search.RealSpace
open Spatial

def signed (x : Form) := [[plain true x],[plain true ((Form.of .z).sub x)]]
def differs (u : Forms) := signed u.x ++ signed u.y ++ signed u.z

def delta (x y : Lift) := (x.num.mul y.den).sub (y.num.mul x.den)

variable {t : Time} {v : V}
def Any (xs : List (List Row)) (t : Time) (v : V) := ∃ x ∈ xs, Accept x t v

theorem any_append (s u : List (List Row)) :
    Any (s++u) t v ↔ Any s t v ∨ Any u t v := by
  simp only [Any,List.mem_append,or_and_right,exists_or]

theorem signed_ok (x : Form) : Any (signed x) t v ↔ x.val t v ≠ 0 := by
  simp [Any,signed,Accept,Good,P.z,P.val,K.val]
  constructor
  · intro p;rcases p with p|p <;> linarith
  intro p
  rcases lt_or_gt_of_ne p with p|p
  · right; exact ⟨p.le,p⟩
  left; exact ⟨p.le,p⟩

theorem differs_ok (u : Forms) : Any (differs u) t v ↔ u.val t v ≠ 0 := by
  simp only [differs,any_append,signed_ok,Forms.val,ne_eq,Prod.mk_eq_zero,not_and_or,or_assoc]

theorem delta_ok {x y : Lift} {p q : V} (l : x.At t v p) (r : y.At t v q) :
    (delta x y).val t v ≠ 0 ↔ p ≠ q := by
  rw [delta,Forms.sub_val,Forms.mul_val,Forms.mul_val,l.2,r.2,
    smul_smul,smul_smul,mul_comm (y.den.val t),← smul_sub]
  simp [(mul_pos l.1 r.1).ne',sub_eq_zero]

variable {n : Nat} {r : Packet n} {D : Solid n}
def distinction (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) (f g : Face n) :=
  match m with
  | .strict =>
    if cost r i f + cost r i g ≤ 2 then
      differs (delta (earlier r s i f) (earlier r s i g))
    else []
  | .weak => if f = g then [] else [[]]

noncomputable def world (D : Solid n) (σ : Fin n → Time) (f : Face n) (p : V) :=
  D.action.place σ (D.tree.path f) p

theorem both_move {s : Pose n} {i : Fin n} {f g : Face n} {p q : V}
    (l : i ∈ D.tree.path f) (r : i ∈ D.tree.path g)
    (hit : world D (time.sweep s i t) f p = world D (time.sweep s i t) g q) :
    world D (time.rest s) f p = world D (time.rest s) g q := by
  obtain ⟨a,ha⟩ := D.action.on_path s i D.tree l p
  obtain ⟨b,hb⟩ := D.action.on_path s i D.tree r q
  change D.action.during s i (D.tree.path f) p t =
    D.action.during s i (D.tree.path g) q t at hit
  rw [ha,hb,Action.inject] at hit
  have eq := D.action.cancel i _ a b hit
  have z := ha D.action.clock.start
  rw [eq,← hb] at z
  unfold Action.during at z
  rw [Clock.initial] at z
  exact z

theorem distinction_ok (rep : Represents r D) (m : Mode) {s : Pose n} {i : Fin n}
    {f g : Face n} {p q : V}
    (l : (earlier r s i f).At t v (world D (time.rest s) f p))
    (u : (earlier r s i g).At t v (world D (time.rest s) g q))
    (hit : world D (time.sweep s i t) f p = world D (time.sweep s i t) g q) :
    Any (distinction r m s i f g) t v ↔
      before m f g (world D (time.rest s) f p) (world D (time.rest s) g q) := by
  cases m with
  | weak => by_cases h : f = g <;> simp [distinction,h,Any,Accept,before]
  | strict =>
    rw [distinction,before]
    split
    · exact (differs_ok _).trans (delta_ok l u)
    next h =>
      have e : i ∈ D.tree.path f ∧ i ∈ D.tree.path g := by
        simp only [cost,rep.tree] at h
        split_ifs at h <;> first | omega | exact ⟨by assumption,by assumption⟩
      simp [Any,both_move e.1 e.2 hit]

private theorem small_signed (x : Form) (b : x.Bound 2) :
    ∀ a ∈ signed x, Bound a 2 ∧ a.length ≤ 1 := by
  simp [signed,Bound]
  exact ⟨b,(Form.Bound.of (r:=.z) (k:=2) (by decide)).sub b⟩

theorem distinction_bound (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) (f g : Face n) :
    ∀ a ∈ distinction r m s i f g, Bound a 2 ∧ a.length ≤ 1 := by
  cases m with
  | weak => by_cases h : f = g <;> simp [distinction,h,Bound]
  | strict =>
    rw [distinction]
    split
    next h =>
      have l := earlier_bound s i r f
      have u := earlier_bound s i r g
      have q : (delta (earlier r s i f) (earlier r s i g)).Bound 2 :=
        (l.2.mul u.1 (by omega)).sub (u.2.mul l.1 h)
      simp only [differs,List.forall_mem_append]
      exact ⟨⟨small_signed _ q.1,small_signed _ q.2.1⟩,small_signed _ q.2.2⟩
    simp

end Bloom.Search.RealSpace
