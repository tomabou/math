import NR15.Tier.XsSeason
import NR15.Tier.WoCost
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

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat

open NR53.Branched.Reduce.Peel Wedge.Spin.Fold
variable {w' : Route F n (Fin n)}

variable {v₂ w₂ : Route F n (Fin n)} {ℓ l₂ m₂ : ℕ}

variable {stops : Set ℕ} {δ : ℤ}


def activeMark (u : Route F n Y) (μ : Fin n → Prop) (k : ℕ) :=
  ∃ i ∈ u.zone k, μ i

/-- Steps outside the common initial part and lying on no marked path. -/
def loose (u : Route F n Y) (v : Route F n Y') (l : ℕ) (stops : Set ℕ)
    (μ : Fin n → Prop) (δ : ℤ) (i : Fin n) :=
  (range l).filter (fun k => v.col k i ≠ 0 ∧ ¬ activeMark v μ k ∧ ¬ Held u v stops μ δ k)

theorem loose_sub (q : RunsTo u' color m') (e : k ∈ stops) (d : 0 ≤ δ)
    (x : k = 0 ∨ FreeOf u μ k i) :
    loose u u' m' stops μ δ i ⊆ exposed u' m' μ i (u.tall k i - (δ+1)) := by
  intro t h
  obtain ⟨g,w,b,l⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨g,w,fun j u a => b ⟨j,u,a⟩,?_⟩
  rcases x with rfl|x
  · have := duration_nonneg u' (t+1) i
    rw [show u.tall 0 i = 0 by simp [Route.tall]]
    omega
  have z : ¬ u'.tall (t+1) i + δ < u.tall k i :=
    fun p => l ⟨i,((q _ (mem_range.mp g)).support i w).1,k,e,x,p⟩
  omega

def checkpoints (d : Postorder.Split.Table) : Set ℕ :=
  {o | ∃ k ≤ d.1, o = Postorder.Split.cut d k}

end NR15.Radius
