import NR15.Tier.WvTest
import NR15.Tier.WtEffect
import NR15.Tier.WsMatch
import NR15.Tier.WsBeam
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Y Y' : Type} {u : Route F n Y} {v : Route F n Y'} {f : Fin n → F}
  {color : Fin n → Bool} {P : Fin n → ℤ} {c : ℤ}
set_option maxHeartbeats 1200000
open NR15.Radius
variable {f' : Fin n → F} {r : (Fin n → F) → F} {w : Fin n}
variable [NeZero n]

variable {Y₀ Y₁ : Type} {z : Route F n Y₀} {x' : Route F n Y₁}
  {D G : Matrix (Fin n) (Fin n) F} {m₀ m₁ : ℕ}


def Evidence (u : Route F n Y) (v : Route F n Y') (color : Fin n → Bool) (k l : ℕ) :=
  ∃ b w, Segment u color k b w ∧
    ∃ f, Track v (l+1) f ((fun y => u.basis (k+b) y w) ∘ screen (u.zone k)) ∧
      ∀ i, f i ≠ 0 → u.price k (u.top k) + (u.dur k:ℤ) ≤ v.price (l+1) i

theorem Evidence.force (r₀ : Evidence u v color k l)
    (a : RunsTo u color m₀) (b₁ : RunsTo v color m₁)
    (k₀ : k < m₀) (l₀ : l < m₁)
    (t : u.basis 0 = LinearMap.id) (t' : v.basis 0 = LinearMap.id)
    (h : u.dur k = v.dur l)
    (c : ∀ z i, i ∈ u.zone k → u.basis k z i = v.basis l z i) :
    ∃ f, Beam u k f ∧ Raised v l f (u.price k (u.top k) + (v.dur l:ℤ)) := by
  obtain ⟨b,w,g,f,d,s⟩ := r₀
  let p := Repair.center w (u.columns k b)
  have u₀ := a k k₀
  have r₁ : Sealed u k (u.zone k) := u₀.closed
  have y := (end_track g).copy r₁ a k₀.le t (v:=v) (l:=l) c
  have z : RunsTo v color (l+1) := fun _ e => b₁ _ (e.trans_le l₀)
  refine ⟨screen (u.zone k) p,?_,rise z t' (Nat.lt_succ_self l) y d s ?_⟩
  · have x : Beam u k p := beam g
    refine ⟨(screen_self u₀.held).trans x.base,?_,?_⟩
    · intro i e f
      rw [screen_self e] at f
      exact x.bound _ e f
    intro i e u v
    rw [screen_self e]
    exact x.inner _ e u v
  intro i e
  rw [crown,v.tall_next,ite_eq_left e,h]
  omega

end NR15.Vote
