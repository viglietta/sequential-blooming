import Blooming.CornerFinishHeight
import Blooming.CornerFinishRest

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace PostT
open Spatial.Panel (place place_inj)
open Spatial.Panel.Strip (member wall base)

def setup (x : Sample) : Pose x :=
  Route.set (register x.input) state (Route.flatBits (register x.input))

theorem flags (x : Sample) : Set x state (setup x) := by
  funext j
  exact Pattern.write_flag _ _ _

theorem active (x : Sample) {j : Flag} (g : state j = true) :
    time.rest (setup x) (x.specimen.index j) = time.finish := by
  simp only [Clock.rest,status x (flags x),g,ite_true]

theorem open_path (x : Sample) {f : Fin (N x+17)}
    (e : kind (face (n:=N x) f) = some .C ∨ kind (face (n:=N x) f) = some .Q) :
    Opened (body x) (time.rest (setup x)) f := by
  intro k m
  rcases Pattern.cover (register x.input) k with ⟨j,rfl⟩|⟨u,rfl⟩
  · apply active (j:=j)
    by_cases h : j = .guard
    · subst j; rfl
    have p := exposed x.specimen (face (n:=N x) f) j h
    erw [number_face] at p
    have q : j ∈ steps (kind (face (n:=N x) f)) := p.mp m
    rcases e with e|e <;> rw [e] at q <;>
      cases j <;> first | rfl | exact False.elim ((by decide : ¬ _) q)
  simp [setup,Clock.rest,Route.set,Route.flatBits,flat]

theorem fan_member {f : Fin (n+17)} (h : kind (face (n:=n) f) = some .Q) : Panel.Strip.member f := by
  rw [←number_face (n:=n) f]
  generalize face (n:=n) f = r at h ⊢
  rcases r with _|⟨j|i⟩
  · cases h
  · simp only [kind] at h
    split at h
    next q => subst j; exact .inr rfl
    cases Option.some.inj h
    exact .inl ⟨0,Nat.zero_le _,rfl⟩
  exact .inl ⟨_,i.isLt,rfl⟩

def ClearT (x : Sample) := (body x).motion.Strict (setup x) (head x)

theorem check (x : Sample) (ok : ∀ u ∈ hints, u.real x state .T)
    (final : ∀ y z : (body x).Point, y.face = (head x).succ → Panel.Strip.member z.face →
      place (body x) (time.rest (setup x)) (wall (N x)) ((body x).lift (head x) y.p) ≠
        place (body x) (time.rest (setup x)) z.face z.p) : ClearT x := by
  apply Solid.full_increase (status x (flags x) .T)
  apply (split_time _ _).mpr
  intro t pos _ y z move still hit
  let key := (mark x y,mark x z)
  have a : Flag.T ∈ steps key.1 := by
    apply (reflected x y (by decide : Flag.T ≠ .guard)).mp
    by_contra h
    exact move ((stationary _ _ h _).trans (stationary _ _ h _).symm)
  have b : Flag.T ∉ steps key.2 :=
    fun m => still ((reflected x z (by decide : Flag.T ≠ .guard)).mpr m)
  have avoid (p : Separate x state .T key) : False :=
    p _ (flags x) y z rfl rfl move still t pos hit
  by_cases d : immediate .T key = true
  · exact avoid (automatic (by decide) d)
  by_cases u : settled hints key = true
  · exact avoid (solved ok u)
  have h : key ∈ residual hints .T := by
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨all_marks x y,all_marks x z⟩,?_⟩
    simp [a,b,d,u]
  rw [left,todo,List.mem_singleton] at h
  have f : y.face = (head x).succ := eq_face .T (by decide) (congrArg Prod.fst h)
  have g : mark x z = some .Q := congrArg Prod.snd h
  have c : Opened (body x) (time.rest (setup x)) ((body x).tree.parent (head x)) := by
    rw [faceC]
    apply open_path
    left
    rw [wall,face_number]
    rfl
  have e := endpoint f c (open_path x (.inr g)) move t hit
  rw [faceC] at e
  exact final y z f (fan_member g) e

theorem clear (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, (∃ a : Panel.Strip (body (X i)), a.OpenSide) → ClearT (X i) := by
  have data := Realize.members hints (fun u i => u.real (X i) state .T)
    (fun u t => u.transfer h box (by decide) (verified u t))
  filter_upwards [data,height_cap h box,cap_distance h box,base_distance h box]
    with i ok low big small opened
  obtain ⟨a,o⟩ := opened
  apply check _ ok
  intro y z hy hz hit
  let x := X i
  let s := time.rest (setup x)
  have f : (body x).onFace (head x).succ y.p := hy ▸ y.mem
  have q : s (Panel.Strip.launch (N x)) = time.finish := active x (j:=.Q) rfl
  by_cases b : z.face = base (N x)
  · have e : (body x).onFace (base (N x)) z.p := b ▸ z.mem
    have r : s (Panel.Strip.release (N x)) = time.finish := active x (j:=.V) rfl
    rw [b,Panel.Strip.about_at a _ q,Panel.Strip.about,r] at hit
    have g : (body x).lift (head x) y.p = fanbase x z.p := place_inj _ _ _ hit
    have m := big _ f
    rw [g] at m
    exact m.not_ge (small _ e).le
  obtain ⟨r,u,j⟩ := o.above hz b z.mem s q
  have k := place_inj _ _ _ (hit.trans u)
  have m := low _ f
  rw [k] at m
  exact j.not_ge m.le

end PostT
end Finish
end
end Bloom.Plan.MeshCert
