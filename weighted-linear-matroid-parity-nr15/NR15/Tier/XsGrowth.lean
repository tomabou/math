import NR15.Tier.XsSeason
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

variable {r₀ : Route F n (Fin n)}
local notation "S₀" => Season r₀ u' v₂ w₂ color m m' l' π init h G stops μ δ


theorem Season.quiet (a : S₀) (e : FreeOf r₀ μ t i) : Quiet (r₀.owner t) π init i :=
  fun j b => a.marked _ (e _ b.symm)

theorem Season.ring (a : S₀) (y : t ∈ stops) (b : FreeOf r₀ μ t i)
    (f : δ < r₀.tall t i) :
    Pattern r₀ m w₂ l' i color (r₀.tall t i - δ) ∧
    FirmAt u' m' i ∧ r₀.price 0 i = w₂.price 0 i := by
  obtain ⟨z,l,r⟩ := a.stop _ y
  have g := a.quiet b
  have x := a.slack
  have w := a.nonneg
  have q := (r.pattern (l:=r₀.tall t i - δ) g (by omega) w).extend (by omega) m
  have c : r₀.tall t i ≤ r₀.tall m i := tall_increasing _ _ (a.ok _ y)
  have t₀ := a.coat.thick q (by omega) (a.thick i) (by omega)
  exact ⟨(q.pass (a.coat.full _ t₀)).reflect a.coat.generated,t₀,
    (r.leaf _ g).trans ((r.fee _ g (by omega)).trans
      ((a.coat.fee _ t₀).trans (congrFun a.coat.leaf _)))⟩

theorem Season.under (a : S₀) (y : t ∈ stops) (e : k < m)
    (c : r₀.tall (k+1) i + δ < r₀.tall t i) : k < t := by
  have h₀ := a.nonneg
  have h₁ := a.slack
  by_contra! v
  have q : r₀.tall t i ≤ r₀.tall (k+1) i := tall_increasing _ _ (by omega)
  omega

theorem Season.same (a : S₀) (y : t ∈ stops) (e : k < m) (g : i ∈ r₀.zone k)
    (b : FreeOf r₀ μ t i) (c : r₀.tall (k+1) i + δ < r₀.tall t i)
    (w : j ∈ r₀.zone k) :
    FreeOf r₀ μ t j ∧ r₀.tall (k+1) j + δ < r₀.tall t j := by
  have d := a.under y e c
  have p := ((a.old k e).join _ _).mpr (.inr ⟨g,w⟩)
  have r : RunsTo r₀ color t := fun _ g => a.old _ (g.trans_le (a.ok _ y))
  have z := joint_crown (k:=k+1) r d p
  unfold crown at z
  exact ⟨fun _ h => b _ ((join_after r d le_rfl p).trans h),by omega⟩

theorem Season.held (a : S₀) (e : k < m) (g : Held r₀ r₀ stops μ δ k)
    (w : i ∈ r₀.zone k) :
    ∃ t ∈ stops, FreeOf r₀ μ t i ∧ r₀.tall (k+1) i + δ < r₀.tall t i := by
  obtain ⟨j,s,t,y,b,c⟩ := g
  exact ⟨t,y,a.same y e s b c w⟩

end NR15.Radius
