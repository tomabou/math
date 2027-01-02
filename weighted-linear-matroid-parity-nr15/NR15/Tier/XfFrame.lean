import NR15.Tier.XeTone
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


theorem Quiet.down (q : RunsTo u color m) (a : k ≤ m)
    (b : Quiet (u.owner m) π init i) : Quiet (u.owner k) π init i :=
  fun j h => b j (join_after q a le_rfl h)

theorem Quiet.trans {q : Fin n → Y} (a : Quiet q π init i) (b : q j = q i) :
    Quiet q π init j := fun _ h => a _ (h.trans b)

theorem Quiet.across (q : RunsTo u color m) (a : k < m)
    (z : i ∈ u.zone k) (g : j ∈ u.zone k)
    (b : Quiet (u.owner m) π init i) : Quiet (u.owner m) π init j :=
  b.trans (join_after q a le_rfl (((q _ a).join _ _).mpr (.inr ⟨g,z⟩)))

structure Report (u : Route F n Y) (v : Route F n Y') (color : Fin n → Bool)
    (m l : ℕ) (π init : Fin n → ℤ) : Prop where
  old : RunsTo u color m
  new : RunsTo v color l
  leaf : ∀ i, Quiet (u.owner m) π init i → u.price 0 i = v.price 0 i
  size : ∀ i, Quiet (u.owner m) π init i → u.tall m i = v.tall l i
  meet : ∀ i, Quiet (u.owner m) π init i → ∀ j, meetAt u m i j = meetAt v l i j
  total : ∀ T : Finset (Fin n),
    (∀ i j, u.owner m i = u.owner m j → color i = color j → (i ∈ T ↔ j ∈ T)) →
    (∀ i ∈ T, Quiet (u.owner m) π init i) →
    ∑ i ∈ T, u.price m i = ∑ i ∈ T, v.price l i

theorem Report.balance (q : Report u u' color m m₁ π init)
    (w : ∀ i j, u.owner m i = u.owner m j → color i = color j → (i ∈ T₀ ↔ j ∈ T₀))
    (r : ∀ i ∈ T₀, Quiet (u.owner m) π init i) :
    ∑ i ∈ T₀, minutes u m i = ∑ i ∈ T₀, minutes u' m₁ i :=
  same_duration q.old q.new (fun i h => q.size i (r _ h))
    (fun i h => q.leaf i (r _ h)) (q.total _ w r)

theorem Report.zone (q : Report u u' color m m₁ π init)
    (w : Quiet (u.owner m) π init i)
    (e : k < m) (x : Age u i k h) (r : o < m₁) (d : Age u' i o h) :
    u.zone k = u'.zone o := by
  ext j
  rw [x.contains q.old e,d.contains q.new r,q.meet _ w,q.size _ w]

theorem Report.at_age (q : Report u u' color m m₁ π init)
    (w : Quiet (u.owner m) π init i) (e : k < m) (x : Age u i k h) :
    ∃ o < m₁, Age u' i o h ∧ u.zone k = u'.zone o := by
  obtain ⟨o,r,d⟩ := Age.exists x.nonneg ((x.end_height e).trans_eq (q.size _ w))
  exact ⟨o,r,d,q.zone w e x r d⟩

end NR15.Radius
