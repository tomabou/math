import NR15.Tier.XePeak
import NR15.Tier.XeTotal
import NR15.Tier.WtGuard
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)}

theorem same_duration (r : RunsTo u color m) (s : RunsTo u' color m₁)
    (a : ∀ i ∈ T₀, u.tall m i = u'.tall m₁ i)
    (b : ∀ i ∈ T₀, u.price 0 i = u'.price 0 i)
    (c : ∑ i ∈ T₀, u.price m i = ∑ i ∈ T₀, u'.price m₁ i) :
    ∑ i ∈ T₀, minutes u m i = ∑ i ∈ T₀, minutes u' m₁ i := by
  have h : ∑ i ∈ T₀, (2 * minutes u m i + u.price 0 i) =
      ∑ i ∈ T₀, (u.price m i + u.tall m i) :=
    sum_congr rfl (fun _ _ => minutes_total r)
  have g : ∑ i ∈ T₀, (2 * minutes u' m₁ i + u'.price 0 i) =
      ∑ i ∈ T₀, (u'.price m₁ i + u'.tall m₁ i) :=
    sum_congr rfl (fun _ _ => minutes_total s)
  simp only [sum_add_distrib,← mul_sum] at h g
  rw [sum_congr rfl a,sum_congr rfl b,c] at h
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (add_right_cancel (h.trans g.symm))

theorem minutes_still (s : Segment u color o b i) (y : i ≠ j) :
    minutes u o j = minutes u (o+b) j := by
  suffices ∀ l ≤ b, minutes u o j = minutes u (o+l) j from this _ le_rfl
  intro l g
  induction l with
  | zero => rw [Nat.add_zero]
  | succ l ih =>
    rw [← Nat.add_assoc,minutes_next,s.same l g,ite_eq_right y,add_zero]
    exact ih (Nat.le_of_succ_le g)

theorem layer_crown (r : RunsTo u color m) (e : k < m) (a : i ∈ u.zone k)
    (b : j ∈ u.zone k) : crown u m i k = crown u m j k := by
  have q := Vote.joint_crown r (k:=k+1) e (((r _ e).join _ _).mpr (.inr ⟨a,b⟩))
  rw [crown,crown,u.tall_next,u.tall_next,ite_eq_left a,ite_eq_left b] at q
  unfold crown
  omega

theorem Age.shifted (r : RunsTo u color m) (e : k < m)
    (a : Age u i k h) (b : j ∈ u.zone k) :
    Age u j k (h + u.tall m j - u.tall m i) := by
  have x := layer_crown r e a.live b
  have y := Vote.joint_crown r (k:=k+1) e (((r _ e).join _ _).mpr (.inr ⟨a.live,b⟩))
  unfold crown at x y
  have := a.start;have := a.stop
  exact ⟨b,by omega,by omega⟩

end NR15.Radius
