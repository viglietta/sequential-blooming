import Blooming.PanelError
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
noncomputable section
variable {α : Type} {ℱ : Filter α} {b f g x y : α → ℝ} {u v : ℝ}

structure Close (ℱ : Filter α) (b : α → ℝ) (f g : α → V) (u : V) : Prop where
  x : Near ℱ b (fun i => (f i).1) (fun i => (g i).1) u.1
  y : Near ℱ b (fun i => (f i).2.1) (fun i => (g i).2.1) u.2.1
  z : Near ℱ b (fun i => (f i).2.2) (fun i => (g i).2.2) u.2.2

namespace Close
variable {F G P Q : α → V} {U W : V}

theorem same (b : α → ℝ) (h : Tendsto F ℱ (𝓝 U)) : Close ℱ b F F U :=
  ⟨Near.same b h.fst_nhds,Near.same b h.snd_nhds.fst_nhds,Near.same b h.snd_nhds.snd_nhds⟩

theorem const (ℱ : Filter α) (b : α → ℝ) (u : V) :
    Close ℱ b (fun _ => u) (fun _ => u) u := same _ tendsto_const_nhds

variable (h : Close ℱ b F G U) (k : Close ℱ b P Q W)
include h
theorem left : Tendsto F ℱ (𝓝 U) := h.x.left.prodMk_nhds (h.y.left.prodMk_nhds h.z.left)
theorem right : Tendsto G ℱ (𝓝 U) := h.x.right.prodMk_nhds (h.y.right.prodMk_nhds h.z.right)
theorem symm : Close ℱ b G F U := ⟨h.x.symm,h.y.symm,h.z.symm⟩
theorem trans (l : Close ℱ b G P U) : Close ℱ b F P U :=
  ⟨h.x.trans l.x,h.y.trans l.y,h.z.trans l.z⟩
theorem smul (t : Near ℱ b f g u) :
    Close ℱ b (fun i => f i • F i) (fun i => g i • G i) (u • U) :=
  ⟨t.mul h.x,t.mul h.y,t.mul h.z⟩
theorem neg : Close ℱ b (fun i => -F i) (fun i => -G i) (-U) :=
  ⟨h.x.neg,h.y.neg,h.z.neg⟩
include k
theorem add : Close ℱ b (fun i => F i + P i) (fun i => G i + Q i) (U+W) :=
  ⟨h.x.add k.x,h.y.add k.y,h.z.add k.z⟩
theorem sub : Close ℱ b (fun i => F i - P i) (fun i => G i - Q i) (U-W) :=
  ⟨h.x.sub k.x,h.y.sub k.y,h.z.sub k.z⟩
theorem dot : Near ℱ b (fun i => Spatial.dot (F i) (P i))
    (fun i => Spatial.dot (G i) (Q i)) (Spatial.dot U W) :=
  ((h.x.mul k.x).add (h.y.mul k.y)).add (h.z.mul k.z)
theorem cross : Close ℱ b (fun i => Spatial.cross (F i) (P i))
    (fun i => Spatial.cross (G i) (Q i)) (Spatial.cross U W) :=
  ⟨(h.y.mul k.z).sub (h.z.mul k.y),(h.z.mul k.x).sub (h.x.mul k.z),
    (h.x.mul k.y).sub (h.y.mul k.x)⟩
end Close
end
end Bloom.Plan.MeshCert.Accuracy
