import Blooming.UniformSignShort

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

structure Reply (I : Type) where
  reg : Option I
  addr : List Port
  out : Word

def Reply.lit (x : K) : Reply I := ⟨none,[],token x⟩

def Reply.eval (r : Reply I) (f : I → K) : Word :=
  match r.reg with
  | none => r.out
  | some i => token (point (f i) r.addr)

structure Quick (w : X → Word) (r : X → Reply I) : Prop where
  reg : Knows w (fun x => (r x).reg)
  addr : Path w (fun x => (r x).addr)
  out : Fast w (fun x => (r x).out)

theorem Quick.via {r : X → Reply I} (h : Quick w r) (j : Y → X)
    (t : Fast v (fun x => w (j x))) : Quick v (fun y => r (j y)) :=
  ⟨h.reg.via j t,h.addr.via j t,h.out.via j t⟩

theorem Quick.switch {t : X → J} (h : Knows w t) (r : J → X → Reply I)
    (f : ∀ j, Quick w (r j)) : Quick w (fun x => r (t x) x) :=
  ⟨casesFast h (fun j a => mark (r j a).reg) (fun j => (f j).reg),
   casesFast h (fun j a => route (r j a).addr) (fun j => (f j).addr),
   casesFast h (fun j a => (r j a).out) (fun j => (f j).out)⟩

theorem Quick.fixed (a : Reply I) : Quick w (fun _ => a) :=
  ⟨Fast.const _,Fast.const _,Fast.const _⟩

def Read (w : X → Word) (f : X → I → K) (a : X → K) :=
  ∃ r : X × List Port → Reply I, Quick (key w) r ∧ ∀ x p,
    (r (x,p)).addr.length ≤ p.length ∧
    (r (x,p)).eval (f x) = token (point (a x) p)

variable {f : X → I → K} {a b : X → K}

theorem Read.localK (h : Local w a) : Read w f a :=
  ⟨fun z => .lit (point (a z.1) z.2),⟨Fast.const (mark (none : Option I)),Fast.const [],h⟩,fun _ _ => ⟨Nat.zero_le _,rfl⟩⟩

theorem Read.slot (i : I) : Read w f (fun x => f x i) :=
  ⟨fun z => ⟨some i,z.2,[]⟩,⟨Fast.const (mark (some i)),second (Fast.self (key w)),Fast.const []⟩,
    fun _ _ => ⟨le_rfl,rfl⟩⟩

theorem Read.switch {t : X → J} (h : Knows w t) (a : J → X → K) (p : ∀ j, Read w f (a j)) :
    Read w f (fun x => a (t x) x) := by
  choose r q u using p
  exact ⟨_,Quick.switch (h.via Prod.fst (first (Fast.self (key w)))) r q,fun x p => u (t x) x p⟩

theorem point_end (x : K) (p : List Port) (d : Port) :
    point x (p ++ [d]) = point (childK x d) p := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change childK (point x (p ++ [d])) q = childK (point (childK x d) p) q
    rw [ih]

theorem dead (p : List Port) : point (.rat 0) p = .rat 0 := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change childK (point (.rat 0) p) q = _
    rw [ih]
    cases q <;> rfl

theorem Read.node {c : X → K} (head : Word) (e : ∀ x, token (c x) = head)
    (h : ∀ d : Port, Read w f (fun x => childK (c x) d)) : Read w f c := by
  choose r q u using h
  have z := Fast.self (key w)
  have pop := route_pop (second z : Path (key w) Prod.snd)
  let step : Option Port → X × List Port → Reply I
    | none, _ => ⟨none,[],head⟩
    | some d, v => r d (v.1,v.2.dropLast)
  have qs : ∀ d, Quick (key w) (step d) := by
    intro d
    cases d with
    | none => exact Quick.fixed _
    | some d => exact (q d).via (fun x : X × List Port => (x.1,x.2.dropLast)) ((first z).pair pop.1)
  refine ⟨_,Quick.switch pop.2 step qs,?_⟩
  intro x p
  induction p using List.reverseRecOn with
  | nil => exact ⟨le_rfl,(e x).symm⟩
  | append_singleton l d _ =>
    simp only [List.getLast?_concat,step,List.dropLast_concat,point_end,List.length_append,
      List.length_singleton]
    exact ⟨Nat.le_succ_of_le (u d x l).1,(u d x l).2⟩

theorem Read.zero : Read w f (fun _ => .rat 0) :=
  localK ((Fast.const (token (.rat 0))).change (fun x => by rw [dead]))

theorem Read.add (u : Read w f a) (v : Read w f b) : Read w f (fun x => (a x).add (b x)) := by
  apply node (c:=fun x => (a x).add (b x)) (token (.add (.rat 0) (.rat 0))) (fun _ => rfl)
  intro d
  cases d
  · exact u
  · exact v
  · exact zero
  · exact zero

theorem Read.sub (u : Read w f a) (v : Read w f b) : Read w f (fun x => (a x).sub (b x)) := by
  apply node (c:=fun x => (a x).sub (b x)) (token (.sub (.rat 0) (.rat 0))) (fun _ => rfl)
  intro d
  cases d
  · exact u
  · exact v
  · exact zero
  · exact zero

theorem Read.mul (u : Read w f a) (v : Read w f b) : Read w f (fun x => (a x).mul (b x)) := by
  apply node (c:=fun x => (a x).mul (b x)) (token (.mul (.rat 0) (.rat 0))) (fun _ => rfl)
  intro d
  cases d
  · exact u
  · exact v
  · exact zero
  · exact zero

end
end Bloom.Search.RealSpace.Radical.Layer
