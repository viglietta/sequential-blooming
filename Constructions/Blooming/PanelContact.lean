import Blooming.PanelChain
import Blooming.Seams

namespace Bloom.Spatial.Panel
open Fan
noncomputable section
variable {n : Nat} {d : Solid n} {c : Chart} {i : Fin n}
  {f g : Fin (n+1)} {u v : Sheet} {s : Fin n → Time} {μ : ℝ}

variable {x y : V} {bs : List Bend}

structure Packed (c : Chart) (d : Solid n) (s : Fin n → Time)
    (f g : Fin (n+1)) (u v : Sheet) (bs : List Bend) (μ : ℝ) : Prop where
  path : Chain c d s f u g v bs
  start : Graph c d f u
  nonneg : 0 ≤ μ
  tiny : μ ≤ 1/16
  variation : Fan.variation bs ≤ μ
  small : ∀ b ∈ bs, b.Small μ
  sign : ∀ x, d.onFace f x → ∀ b ∈ bs, b.delta (c.read x) ≤ 0

theorem ordinary (p : Packed c d s f g u v bs μ) (hx : d.onFace f x)
    (right : ∀ b ∈ bs, 0 ≤ b.delta (c.read y))
    (hit : place d s f x = place d s g y) :
    x = y ∧ ∀ t, place d t f x = place d t g y := by
  have a := p.start.tight.mp hx.2
  obtain ⟨e,z⟩ := flat_only (p.path.patch a p.small) p.nonneg p.tiny p.variation
    (p.sign x hx) right (p.path.hit hit)
  have k := c.inject e
  subst y
  exact ⟨rfl,(p.path.fixed a z).2⟩

theorem guard {w : Sheet} {k : ℝ} (l : Link c d i v w)
    (p : Packed c d s f (d.tree.parent i) u v bs μ)
    (opened : Guard.Opened (l.outward s) k) (small : μ ≤ k / 4096)
    (hx : d.onFace f x) (hy : d.onFace i.succ y)
    (hit : place d s f x = place d s i.succ y) :
    x = y ∧ ∀ t, place d t f x = place d t i.succ y := by
  have a := p.start.tight.mp hx.2
  have b := l.last.tight.mp hy.2
  have j := l.first.below hy.1
  have low : (l.outward s).delta (c.read y) ≤ 0 := by
    simp only [Link.outward,Bend.delta,Sheet.residual] at b j ⊢
    linarith
  have e1 : -(l.outward s).delta (c.read x) ≤ Guard.diff (c.read x) bs := by
    have h := l.last.below hx.1
    rw [p.path.diff]
    simp only [Link.outward,Bend.delta,Sheet.residual] at h a ⊢
    linarith
  have e2 : Guard.diff (c.read y) bs ≤ -(l.outward s).delta (c.read y) := by
    have h := p.start.below hy.1
    rw [p.path.diff]
    simp only [Link.outward,Bend.delta,Sheet.residual] at h b ⊢
    linarith
  rw [place_step] at hit
  have e := (p.path.hit hit).trans (l.direct s y)
  obtain ⟨q,_,same⟩ := Guard.separate opened b low (p.path.patch a p.small)
    p.nonneg small p.variation (p.sign x hx) e1 e2
    (congrArg Prod.fst e) (congrArg (fun z : V => z.2.1) e)
  have eq := c.inject q
  subst y
  obtain ⟨z,h⟩ := p.path.fixed a same
  refine ⟨rfl,fun t => ?_⟩
  rw [place_step,d.fixes _ _ hy.2 (l.first.tight.mpr z),h]

theorem glued {p q : d.Point} (h : ∀ s, place d s p.face p.p = place d s q.face q.p) :
    d.Glued p q :=
  Solid.permanent ⟨⟨folded _,h _⟩,fun _ => ⟨folded _,h _,h _⟩⟩

end
end Bloom.Spatial.Panel
