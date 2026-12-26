import Blooming.EmitPlaneFan
import Blooming.AngularSmallSeedProfile

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

open Cert.Ref.Axes (A B C)
open Angular.Fan (Ordered Profile Window breakAt allowance)

theorem axis_real (d : Probe) :
    (axisA d:ℝ) = Cert.Ref.Axes.val (realData d) A ∧
    (axisB d:ℝ) = Cert.Ref.Axes.val (realData d) B ∧
    (axisC d:ℝ) = Cert.Ref.Axes.val (realData d) C := by
  simp only [axisC,axisB,axisA,axisDet]
  push_cast
  exact ⟨rfl,rfl,rfl⟩

variable {v : Fixed} {c : ℚ} {p : Probe} {s : Seed (size v)}

theorem cost_eq (x : Hit) :
    (price x:ℝ) = Angular.Fan.width (register x.1) (atSite x) := by
  unfold price valueAt groupAt
  cases atSite x <;> simp [weight,group,Angular.Fan.width]

theorem ridge_eq (hc : 0 < c) (one : c ≤ 1) (t : Triangle p) (i : Fin (size v)) :
    ((ridge c p ⟨v,i⟩).mass:ℝ) = (fan v hc one t).β i ∧
    ((ridge c p ⟨v,i⟩).slope:ℝ) = (fan v hc one t).slope i ∧
    ((ridge c p ⟨v,i⟩).start:ℝ) = (fan v hc one t).start i := by
  simp only [ridge]
  push_cast
  simp only [(axis_real _).1,(axis_real _).2.1,(axis_real _).2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem mass_le (hc : 0 < c) (one : c ≤ 1) (t : Triangle p) (i : Fin (size v)) :
    ((ridge c p ⟨v,i⟩).mass:ℝ) ≤ allowance (register v) (step c v) i := by
  let f := fan v hc one t
  have u := (Cert.Ref.Axes.values (f.fits i)).2.2.1.2
  rw [(ridge_eq hc one t _).1]
  suffices (f.β i) ≤ f.coeff i by
    apply this.trans
    change ((step c v:ℝ)^4 * price ⟨v,i⟩) ≤ _
    rw [cost_eq]
    exact le_rfl
  exact mul_le_of_le_one_right (f.pos i).le (by linarith only [u])

theorem ordered (hc : 0 < c) (one : c ≤ 1) (t : Triangle p)
    (u : ∀ i, s.item i = ridge c p ⟨v,i⟩) : Ordered s := by
  let f := fan v hc one t
  have lo (i : Fin (size v)) : ((s.item i).slope:ℝ) = f.slope i := by
    rw [u,(ridge_eq hc one t i).2.1]
  have st (i : Fin (size v)) : ((s.item i).start:ℝ) = f.start i := by
    rw [u,(ridge_eq hc one t i).2.2]
  have eq (i : Fin (size v)) (r : ℝ) : breakAt (s.item i) r = f.D r i := by
    rw [breakAt,st,lo,f.line]
  have dec (r : ℝ) (a : 788 ≤ r) (b : r ≤ 832)
      (i j : Fin (size v)) (e : i < j) :
      breakAt (s.item j) r < breakAt (s.item i) r := by
    rw [eq,eq]
    linarith only [f.order a b i j e,f.positive]
  refine ⟨?_,?_,?_,dec _ le_rfl (by norm_num),dec _ (by norm_num) le_rfl⟩
  · intro i
    rw [u,(ridge_eq hc one t _).1]
    exact f.beta i
  · intro i
    rw [lo]
    constructor <;> linarith only [f.rising i]
  intro i
  rw [st]
  exact f.crossing i

theorem profile (hc : 0 < c) (one : c ≤ 1/4096) (t : Triangle p)
    (u : ∀ i, s.item i = ridge c p ⟨v,i⟩) (a : s.t = step c v)
    (w : Window s) (k : 0 < s.csc) (g : 0 ≤ s.cot) :
    Profile v s := by
  have z : c ≤ 1 := one.trans (by norm_num)
  have e : Scale.Small (MachineGraph.scaleBudget (register v)) (1/4096) s.t := by
    rw [a]
    have r := small hc z v
    exact ⟨r.big,by norm_num,r.pos,r.scale.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr one)⟩
  refine ⟨w,ordered hc z t u,?_,g,e,?_⟩
  · have p : 0 < s.t := by exact_mod_cast e.pos
    unfold Seed.taper Seed.η Seed.κ
    positivity
  intro i
  rw [a,u]
  exact mass_le hc z t i

end
end Bloom.Plan.EmitPlane.Instrument
