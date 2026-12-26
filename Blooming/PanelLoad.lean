import Blooming.PanelPark

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

theorem loading_small (a : Strip d) (k : Near d) {x} (h : d.onFace (smallFace n) x) :
    mag (place d s (smallFace n) x) ≤ 300 := by
  obtain ⟨y,l,r,p⟩ := k.pivot
  change mag (place d s (smallHinge n).succ x) ≤ _
  rw [place_step,a.tree,smallHinge,tree_parent]
  have w : d.tree.parent (smallHinge n) = number H := by rw [a.tree,smallHinge,tree_parent];rfl
  have e := d.fixes (smallHinge n) y l.2 (by rw [w];exact r.2) (s (smallHinge n)).val
  have u := mag_moved _ _ x _ e
  change mag (place d s (number H) ((d.hinge (smallHinge n)).act (s (smallHinge n)).val x)) ≤ _
  rw [place,show number (n:=n) H = 0 from rfl,d.tree.root]
  exact u.trans (by linarith only [p,k.bounds _ h])

theorem middle_fixed (a : Strip d) (hs : Loading s) (x : V) :
    place d s (middle n) x = x := by
  apply fixed_on_load a hs
  · rintro (⟨j,h,e⟩|e)
    · have u : I = F j h := by simpa only [middle,atF,face_number] using congrArg face e
      cases j with
      | zero => cases u
      | succ j => cases u
    · exact absurd e (by simp [middle,number,gate])
  simp [middle,smallFace,number]

theorem Clearance.load (b : a.Clearance) (k : Near d) (hs : Loading s) : Far d s := by
  intro p q m h adj hit
  obtain ⟨y,e,u⟩ := b.toLocal.tube s m p.mem
  have high := b.toLocal.stand m h p.mem
  have dep : 0 ≤ (a.axes.read p.p).2.1 := le_trans (by positivity) (b.depth _ p.mem.1)
  obtain ⟨ρ,hr,hq,_⟩ := b.joint
  change place d s p.face p.p = place d s q.face q.p at hit
  rw [e] at hit
  have launch0 : s (launch n) = time.finish := hs .Q
  change place d s (launch n).succ y = _ at hit
  rw [place_step,a.launch_parent,launch0,middle_fixed a hs] at hit
  change (d.hinge (launch n)).act 1 y = _ at hit
  by_cases z : q.face = smallFace n
  · obtain ⟨v,i,j,pv⟩ := k.panel
    have f := d.fixes (launch n) v i.2 (by rw [a.launch_parent];exact j.2) 1
    have g := mag_back _ _ y _ f
    rw [hit,z] at g
    have r := loading_small (s:=s) a k (x:=q.p) (z ▸ q.mem)
    have t := u.large high
    have size : mag (a.axes.read y) = mag y := congrArg Real.sqrt (a.axes.scalar _ _)
    linarith only [r,g,t,pv,size]
  rw [fixed_on_load a hs adj.1 z] at hit
  have t := b.outgoing.dot_pos hr high dep u
  rw [← a.eval_at hq,a.base_tip ρ,hit] at t
  exact (sub_pos.mp t).not_ge (q.mem.1 _)

end
end Bloom.Spatial.Panel.Strip
