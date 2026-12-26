import Blooming.EmitPlaneNear

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Filter Topology
open MeshCert.Accuracy
noncomputable section

def UniformWith (P : ℚ → MeshCert.Sample → Prop) :=
  ∃ b : ℚ, 0 < b ∧ b ≤ limit ∧ ∀ c, 0 < c → c ≤ b →
    ∀ Y : MeshCert.Sample, Y.seed = output c Y.input → P c Y

theorem lift_trend (P : ℚ → MeshCert.Sample → Prop)
    (pass : ∀ (c : ℕ → ℚ) (X : ℕ → MeshCert.Sample),
      Trend atTop c X Reference.truth → ∀ᶠ i in atTop, P (c i) (X i)) :
    UniformWith P := by
  suffices u : ∃ b : ℚ, 0 < b ∧ b ≤ limit ∧
      ∀ i : Trial, 0 < i.c → i.c ≤ b → P i.c i.data by
    obtain ⟨b,h,l,r⟩ := u
    exact ⟨b,h,l,fun c hc lc Y e => r ⟨c,Y,e⟩ hc lc⟩
  apply lift_small Trial.c (fun i => i.data.input) (fun i => P i.c i.data)
  intro e x hx a q h
  let X := fun i => (e i).data
  let c := fun i => (e i).c
  have p : ∀ᶠ i in atTop, 0 < c i ∧ c i ≤ 1/4096 :=
    Eventually.of_forall fun i => ⟨(a i).1,(a i).2.trans limit_le⟩
  have t := step_limit (fun i => (X i).input) (p.mono fun _ y => y.1) q
  have k : Trend atTop c X x := ⟨fun i => (e i).eq,fun i => (a i).1,fun i => (a i).2,q,hx,h,
    limits (X:=X) (c:=c) (s:=fun i => command (c i) (X i).input)
    hx p t h (Eventually.of_forall fun i => (e i).eq)⟩
  exact pass c X (k.truth_eq ▸ k)

theorem UniformWith.both {P Q : ℚ → MeshCert.Sample → Prop}
    (u : UniformWith P) (v : UniformWith Q) : UniformWith (fun c x => P c x ∧ Q c x) := by
  obtain ⟨b,p,l,h⟩ := u
  obtain ⟨a,q,_,k⟩ := v
  exact ⟨min b a,lt_min p q,(min_le_left ..).trans l,fun c y z x e =>
    ⟨h c y (z.trans (min_le_left ..)) x e,k c y (z.trans (min_le_right ..)) x e⟩⟩

theorem UniformWith.eventual {P : ℚ → MeshCert.Sample → Prop}
    (u : UniformWith P) {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → MeshCert.Sample}
    {v : PhysicalTest.Point} (k : Trend ℱ c X v) : ∀ᶠ i in ℱ, P (c i) (X i) := by
  obtain ⟨b,p,_,e⟩ := u
  have h : (0:ℝ) < b := by exact_mod_cast p
  filter_upwards [k.tend.eventually (ge_mem_nhds h)] with i r
  exact e _ (k.pos i) ((Rat.cast_le (K:=ℝ)).mp r) _ (k.eq i)

theorem Uniform.eventual {P : MeshCert.Sample → Prop}
    (u : Uniform P) {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → MeshCert.Sample}
    {v : PhysicalTest.Point} (k : Trend ℱ c X v) : ∀ᶠ i in ℱ, P (X i) :=
  UniformWith.eventual (P:=fun _ => P) u k

end
end Bloom.Plan.EmitPlane.Instrument.Forge
