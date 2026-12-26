import Blooming.UniformSignTree

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits

def fraction : Term → Term × Term
  | .lit q => (.lit q,.lit 1)
  | .root q => (.root q,.lit 1)
  | .add a b =>
    let x := fraction a
    let y := fraction b
    (.add (.mul x.1 y.2) (.mul x.2 y.1),.mul x.2 y.2)
  | .sub a b =>
    let x := fraction a
    let y := fraction b
    (.sub (.mul x.1 y.2) (.mul x.2 y.1),.mul x.2 y.2)
  | .mul a b =>
    let x := fraction a
    let y := fraction b
    (.mul x.1 y.1,.mul x.2 y.2)
  | .inv a =>
    let x := fraction a
    (.mul x.1 x.2,.pick (.sign x.1) (.mul x.1 x.1) (.lit 1))
  | _ => (.lit 0,.lit 1)

def bottom : Term → Gate
  | .lit q => .lit q
  | .add a b => .add (bottom a) (bottom b)
  | .sub a b => .sub (bottom a) (bottom b)
  | .mul a b => .mul (bottom a) (bottom b)
  | .scale q a => .mul (bottom a) (.lit q)
  | .pick a b c => .choose (bottom a) (bottom b) (bottom c) (bottom b)
  | .sign a => .sign (bottom a)
  | .choose a b c d => .choose (bottom a) (bottom b) (bottom c) (bottom d)
  | _ => .lit 0

structure Three where
  lo : Term
  hi : Term
  gate : Term

def norm (q : ℚ) (a b : Term) : Term := .sub (.mul a a) (.scale (C.rad q) (.mul b b))

def oneSign (q : ℚ) (a b : Term) : Term :=
  if q ≤ 0 then .sign a else
    .choose (.sign (norm q a b)) (.sign b)
      (.choose (.sub (.sign a) (.sign b)) (.lit 0) (.sign a) (.lit 0)) (.sign a)

def cut (q : ℚ) : Term → Three
  | .lit a => ⟨.lit a,.lit 0,.lit a⟩
  | .root a =>
    if a = q then ⟨.lit 0,.lit 1,.lit 0⟩ else ⟨.root a,.lit 0,.lit 0⟩
  | .add a b =>
    let x := cut q a
    let y := cut q b
    ⟨.add x.lo y.lo,.add x.hi y.hi,.lit 0⟩
  | .sub a b =>
    let x := cut q a
    let y := cut q b
    ⟨.sub x.lo y.lo,.sub x.hi y.hi,.sub x.gate y.gate⟩
  | .mul a b =>
    let x := cut q a
    let y := cut q b
    ⟨.add (.mul x.lo y.lo) (.scale (C.rad q) (.mul x.hi y.hi)),
     .add (.mul x.lo y.hi) (.mul x.hi y.lo),.lit 0⟩
  | .scale t a =>
    let x := cut q a
    ⟨.scale t x.lo,.scale t x.hi,.lit 0⟩
  | .pick a b c =>
    let x := cut q a
    let y := cut q b
    let z := cut q c
    ⟨.pick x.gate y.lo z.lo,.pick x.gate y.hi z.hi,.lit 0⟩
  | .sign a =>
    let x := cut q a
    ⟨.lit 0,.lit 0,oneSign q x.lo x.hi⟩
  | .choose a b c d =>
    ⟨.lit 0,.lit 0,.choose (cut q a).gate (cut q b).gate (cut q c).gate (cut q d).gate⟩
  | _ => ⟨.lit 0,.lit 0,.lit 0⟩

def ringAt : (l : List ℚ) → Term → C l
  | [], x => .base (bottom x)
  | q::l,x => .pair (ringAt l (cut q x).lo) (ringAt l (cut q x).hi)

def gateAt : List ℚ → Term → Gate
  | [],x => bottom x
  | q::l,x => gateAt l (cut q x).gate

variable (l : List ℚ)

theorem add_ok (a b : Term) : ringAt l (.add a b) = (ringAt l a).add (ringAt l b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons q l ih => simp only [ringAt,cut,ih,C.add]

theorem sub_ok (a b : Term) : ringAt l (.sub a b) = (ringAt l a).sub (ringAt l b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons q l ih => simp only [ringAt,cut,ih,C.sub]

theorem scale_ok (t : ℚ) (a : Term) :
    ringAt l (.scale t a) = (ringAt l a).scale t := by
  induction l generalizing a with
  | nil => rfl
  | cons q l ih => simp only [ringAt,cut,ih,C.scale]

theorem mul_ok (a b : Term) : ringAt l (.mul a b) = (ringAt l a).mul (ringAt l b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons q l ih => simp only [ringAt,cut,add_ok,scale_ok,ih,C.mul]

theorem pick_ok (a b c : Term) :
    ringAt l (.pick a b c) = (ringAt l b).pick (gateAt l a) (ringAt l c) := by
  induction l generalizing a b c with
  | nil => rfl
  | cons q l ih => simp only [ringAt,gateAt,cut,ih,C.pick]

theorem lit_ok (a : ℚ) : ringAt l (.lit a) = C.lit l a := by
  induction l generalizing a with
  | nil => rfl
  | cons q l ih => simp only [ringAt,cut,ih,C.lit]

theorem root_ok (a : ℚ) : ringAt l (.root a) = C.root l a := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases e : a = q <;> simp [e,ringAt,cut,lit_ok,C.root,ih]

theorem gate_lit (a : ℚ) : gateAt l (.lit a) = Gate.lit a := by
  induction l with
  | nil => rfl
  | cons q l ih => exact ih

theorem gate_sub (a b : Term) : gateAt l (.sub a b) = (gateAt l a).sub (gateAt l b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons q l ih => exact ih _ _

theorem gate_choose (a b c d : Term) :
    gateAt l (.choose a b c d) = Gate.choose (gateAt l a) (gateAt l b) (gateAt l c) (gateAt l d) := by
  induction l generalizing a b c d with
  | nil => rfl
  | cons q l ih => exact ih _ _ _ _

theorem sign_ok (a : Term) : gateAt l (.sign a) = (ringAt l a).sign := by
  induction l generalizing a with
  | nil => rfl
  | cons q l ih =>
    rw [gateAt,cut,ringAt,C.sign]
    simp only [oneSign]
    split
    · exact ih _
    simp only [gate_choose,gate_sub,gate_lit,ih,norm,sub_ok,mul_ok,scale_ok]
    rfl

theorem fraction_ok (x : K) :
    ringAt l (fraction (embed x)).1 = (x.compile l).num ∧
    ringAt l (fraction (embed x)).2 = (x.compile l).den := by
  induction x with
  | rat q | root q => simp [embed,fraction,lit_ok,root_ok,K.compile,Frac.of]
  | inv a h =>
    simp only [embed,fraction,mul_ok,pick_ok,lit_ok,sign_ok,h,K.compile,Frac.inv,and_self]
  | add a b u v | sub a b u v | mul a b u v =>
    simp only [embed,fraction,add_ok,sub_ok,mul_ok,u,v,K.compile,Frac.add,Frac.sub,Frac.mul,and_self]

theorem lowered (x : K) :
    gateAt l (.sign (fraction (embed x)).1) = (x.compile l).num.sign := by
  rw [sign_ok,(fraction_ok l x).1]

end Bloom.Search.RealSpace.Radical.Uniform
