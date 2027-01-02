import NR15.Tier.XcRanks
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

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}


theorem TogetherFrom.pin (e : k < m) (x : i ∈ area n y.tape k) (g : o < m)
    (v : j ∈ area n y.tape o)
    (a : TogetherFrom y m i j (level y (k+1) i) (level y (o+1) j)) :
    (y.flags k).1 = (y.flags o).1 := by
  have z := a.2 0 (by rw [add_zero]; exact level_mono y i e)
  rwa [add_zero,add_zero,pointer_at x e,pointer_at v g] at z

theorem TogetherFrom.identical (q : RunsTo (R) color m) (e : k < m) (x : i ∈ area n y.tape k)
    (g : o < m) (v : j ∈ area n y.tape o)
    (a : TogetherFrom y m i j (level y (k+1) i) (level y (o+1) j)) :
    k = o := by
  have t := a.pin e x g v
  have d := a.1
  rcases lt_trichotomy k o with b|b|b
  · have := height_order q b g x v t
    omega
  · exact b
  have := height_order q b e v x t.symm
  omega

structure Mounted (n : ℕ) (y : Refill.File F) (z : Cabinet F) : Prop where
  stack : ∀ i : Fin n, piles n z i = y.pile n y.count i
  head : ∀ i : Fin n, pinOf z i = (y.cell i.val y.count).1

theorem Mounted.size (a : Mounted n y z) :
    depthOf z i = level y y.count i := by rw [depthOf,a.stack];rfl

theorem Mounted.name (a : Mounted n y z) :
    pointed z i.val k = pointer y y.count i k := by
  change savedName (piles n z i) (pinOf z i) k = _
  rw [a.stack,a.head];rfl

theorem Mounted.path (a : Mounted n y z) :
    Aligned z i j k l' ↔ k ≤ level y y.count i ∧ TogetherFrom y y.count i j k l' := by
  constructor
  · intro h
    exact ⟨by rw [← a.size];exact h.valid, by rw [← a.size,← a.size];exact h.delta,
      fun t e => by rw [← a.name,← a.name];exact h.agree t (by rwa [a.size])⟩
  rintro ⟨h,t,d⟩
  exact ⟨by rwa [a.size], by rw [a.size,a.size];exact t,
    fun v e => by rw [a.name,a.name];exact d v (by rwa [← a.size])⟩

theorem Mounted.support (a : Mounted n y z) (q : RunsTo (R) color y.count)
    (e : k < y.count) (x : i ∈ area n y.tape k) :
    j ∈ area n y.tape k ↔ ∃ l > 0, Aligned z i j (level y (k+1) i) l := by
  constructor
  · intro h
    exact ⟨_,by rw [level_add h];omega,a.path.mpr ⟨level_mono y i e,pairing q e x h⟩⟩
  rintro ⟨l,t,r⟩
  obtain ⟨g,c⟩ := a.path.mp r
  have d : l ≤ level y y.count j := by have := c.1;omega
  obtain ⟨o,u,w,rfl⟩ := level_exists t d
  rw [c.identical q e x u w]
  exact w

end NR15.Radius
