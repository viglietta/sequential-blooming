import Blooming.Decision

namespace Bloom.Search.Binary.Alternatives
open Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps

variable {L : Complexity.Language}

def Accept (L : Complexity.Language) (seen : Bool) (w : Word) :=
  ∃ qs, pack qs = w ∧ (seen = true ∨ ∃ q ∈ qs, L q)

theorem nil (a : Bool) : Accept L a [] ↔ a = true := by
  constructor
  · rintro ⟨_|⟨q,qs⟩,eq,h⟩
    · simpa using h
    contradiction
  · exact fun h => ⟨[],rfl,.inl h⟩

theorem bad (a : Bool) (u : Word) : ¬Accept L a (false::u) := by
  rintro ⟨_|⟨q,qs⟩,e,_⟩ <;> simp [pack] at e

theorem truncated (a : Bool) (u : Word) (h : pairWords (firstWord u) (secondWord u) ≠ u) :
    ¬Accept L a (true::u) := by
  rintro ⟨_|⟨q,qs⟩,e,_⟩
  · contradiction
  have eq : pairWords q (pack qs) = u := (List.cons.inj e).2
  subst u
  simp at h

theorem cons (a b : Bool) (q t : Word) (spec : b = true ↔ L q) :
    Accept L a (true::pairWords q t) ↔ Accept L (a || b) t := by
  constructor
  · rintro ⟨_|⟨v,vs⟩,e,h⟩
    · contradiction
    have eq : pairWords v (pack vs) = pairWords q t := (List.cons.inj e).2
    have hv := congrArg firstWord eq
    have ht := congrArg secondWord eq
    simp only [firstWord_pair] at hv
    simp only [secondWord_pair] at ht
    subst v
    refine ⟨vs,ht,?_⟩
    simp only [Bool.or_eq_true,spec]
    rcases h with s|⟨x,m,hx⟩
    · exact .inl (.inl s)
    rcases List.mem_cons.mp m with rfl|u
    · exact .inl (.inr hx)
    exact .inr ⟨x,u,hx⟩
  rintro ⟨qs,rfl,h⟩
  refine ⟨q::qs,rfl,?_⟩
  simp only [Bool.or_eq_true,spec] at h
  rcases h with (s|u)|⟨x,m,hx⟩
  · exact .inl s
  · exact .inr ⟨q,List.mem_cons_self,u⟩
  exact .inr ⟨x,List.mem_cons_of_mem _ m,hx⟩

structure Routine (L : Complexity.Language) where
  init : Word → Word
  update : Word → Word
  answer : Word → Bool
  c : Nat
  k : Nat
  init_time : PolyTime init
  step_time : PolyTime update
  trace : ∀ x, Cycle.Trace update (powerBound c k x.length) (init x) (answer x)
  spec : ∀ x, answer x = true ↔ L x

theorem exists_routine (h : TapeSpace.InPSPACE L) : Nonempty (Routine L) := by
  obtain ⟨i,u,a,c,k,s,t,r,f⟩ := Tape.checkpoints h
  exact ⟨⟨i,u,a,c,k,s,t,r,f⟩⟩

variable (P : Routine L)
def outer (a : Bool) (w : Word) := false::false::a::w
def inner (a : Bool) (w z : Word) := false::true::a::pairWords w z

def parse (a : Bool) (w : Word) :=
  if w = [] then [true,a]
  else if w.headD false then
    let u := w.drop 1
    if pairWords (firstWord u) (secondWord u) = u then
      inner a (secondWord u) (P.init (firstWord u))
    else [true,false]
  else [true,false]

def work (a : Bool) (u : Word) :=
  let x := P.update (secondWord u)
  if x.headD false then
    if (x.drop 1).headD false then outer (a || true) (firstWord u)
    else outer (a || false) (firstWord u)
  else inner a (firstWord u) x

def step (v : Word) :=
  let a := v[2]?.getD false
  if v[1]?.getD false then work P a (v.drop 3)
  else parse P a (v.drop 3)

theorem parse_time (a : Bool) : PolyTime (parse P a) := by
  open GateInit in
    have u := drop_poly polyTime_id (const_poly [true])
    have q := firstWord_polyTime.comp u
    have t := secondWord_polyTime.comp u
    have chk := eq_poly (pair_poly q t) u
    have run := cat_poly (const_poly [false,true,a]) (pair_poly t (P.init_time.comp q))
    refine polyTime_congr (fun w => ?_) (cond_poly (eq_poly polyTime_id (const_poly [])) (const_poly [true,a])
      (cond_poly polyTime_id (cond_poly chk run (const_poly [true,false]))
        (const_poly [true,false])))
    simp only [parse,Function.comp_def,List.headD_cons,decide_eq_true_eq]
    rfl

theorem work_time (a : Bool) : PolyTime (work P a) := by
  open GateInit in
    have u := P.step_time.comp secondWord_polyTime
    have done (b : Bool) := cat_poly (const_poly [false,false,a||b]) firstWord_polyTime
    have out := cond_poly (drop_poly u (const_poly [true])) (done true) (done false)
    have next := cat_poly (const_poly [false,true,a]) (pair_poly firstWord_polyTime u)
    refine polyTime_congr (fun v => ?_) (cond_poly u out next)
    rfl

theorem step_time : PolyTime (step P) := by
  open GateInit in
    have k (n : Nat) := drop_poly polyTime_id (const_poly (List.replicate n false))
    have branch (b : Bool) :=
      cond_poly (k 1) ((work_time P b).comp (k 3)) ((parse_time P b).comp (k 3))
    refine polyTime_congr (fun v => ?_) (cond_poly (k 2) (branch true) (branch false))
    cases v with
    | nil => rfl
    | cons _ u =>
      cases u with
      | nil => rfl
      | cons b t =>
        cases t with
        | nil => cases b <;> rfl
        | cons a v => cases b <;> cases a <;> rfl

theorem boot_time : PolyTime (outer false) :=
  GateInit.cat_poly (GateInit.const_poly [false,false,false]) polyTime_id

end Bloom.Search.Binary.Alternatives
