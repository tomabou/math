import NR15.Tier.GaClip
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000

open Branched.Rescan.Renew


namespace Prepared
variable (a₀ : Prepared D book α J side)
include a₀

theorem segment_before (h : k ≤ D.size) (t : 0 < k)
    (v : k = D.size ∨ D.accept k = true) :
    ∃ (γ : Spin.Structure (Fin n)) (b j : ℕ) (e : Fin (D.ids j).1.1 ↪ Fin n),
      Focus D book α J side j γ b (D.ids j) e ∧ j < k ∧ k = j+D.blocks j := by
  have p : k-1 < D.size := by omega
  obtain ⟨γ,b,u,d,w⟩ := a₀.tagged.row (a₀.tagged.full.partition.room p)
  obtain ⟨j,e,f⟩ := a₀.at_root u (by omega)
  obtain ⟨l,r⟩ := (f.slots.pages a₀.tagged.full p).mp ⟨d,w⟩
  have q : j < k := by omega
  refine ⟨_,_,_,_,f,q,?_⟩
  have y : j + D.blocks j ≤ D.size := f.slots.room
  by_contra z
  exact f.slots.skipped a₀.tagged f.root q (show k < j + D.blocks j by omega)
    (v.resolve_left (by omega))

theorem combine {P : ℕ → Prop} (start : P 0)
    (step : ∀ {m : ℕ} [NeZero m] {γ : Spin.Structure (Fin n)} {j b : ℕ} {e : Fin m ↪ Fin n},
      Focus D book α J side j γ b (D.ids j) e → P j → P (j+D.blocks j)) : P D.size := by
  suffices ∀ k ≤ D.size, k = D.size ∨ D.accept k = true → P k from this _ le_rfl (.inl rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b v
    rcases Nat.eq_zero_or_pos k with rfl|t
    · exact start
    obtain ⟨γ,b,j,e,f,q,w⟩ := a₀.segment_before b t v
    let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
    rw [w]
    exact step f (ih _ q f.slots.left.le (.inr f.accepted))

end Prepared
end NR53.Repair.Actual.Forest.Review
