import NR15.Tier.WvTest
import NR15.Tier.WtEffect
import NR53.TieLabExchange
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


/-- A surviving quiet level is high in a projected old-pivot test
after normalising the actual raw prefix. -/
theorem reprice (a : Segment u color k b w)
    (x : RunsTo z color m)
    (g : z.basis 0 = LinearMap.id) (s : t ≤ m)
    (d : Carries (u.price (k+b)) (z.price m) G)
    (j : Pulls G (z.basis m) (u.basis (k+b)))
    (h : Sealed z t (u.zone k))
    (p : ∀ i ∈ u.zone k, z.price t i = x'.price (l+1) i)
    (e : ∀ y i, i ∈ u.zone k → z.basis t y i = x'.basis (l+1) y i)
    (y : Retie.Between color (x'.price (l+1)) (v.price (l+1))
      (x'.basis (l+1)) (v.basis (l+1)) D)
    (t₀ : ∀ i ∈ u.zone k, crown z m i t ≤ crown u (k+b) i (k+1)) :
    ∃ f, Track v (l+1) f ((fun y => u.basis (k+b) y w) ∘ screen (u.zone k)) ∧
      ∀ i, f i ≠ 0 → u.price k (u.top k) + (u.dur k:ℤ) ≤ v.price (l+1) i := by
  have b₀ : Track u (k+b) (axis F w) (fun y => u.basis (k+b) y w) := fun y => axis_dot _ _
  have y₀ : ∀ i, axis F w i ≠ 0 → u.price (k+b) w ≤ u.price (k+b) i := by
    intro i v
    by_cases e : i = w
    · rw [e]
    simp [axis,Pi.single_apply,e,Ne.symm e] at v
  obtain ⟨f,s₀,g₀⟩ := retreat x s (b₀.pull j) (carry_bound d y₀)
  have v₀ := s₀.copy h x s g (v:=x') (l:=l+1) e
  refine ⟨_,v₀.pull y.pull,carry_bound y.keep ?_⟩
  intro i c
  by_cases u₁ : i ∈ u.zone k
  · rw [screen_self u₁] at c
    have c₀ := g₀ i c
    have d₀ := t₀ i u₁
    have h₀ := end_cost a u₁
    rw [p _ u₁,crown] at c₀
    rw [crown,crown,u.tall_next,ite_eq_left u₁] at d₀
    rw [crown] at h₀
    omega
  exact (c (ite_eq_right u₁)).elim

end NR15.Vote
