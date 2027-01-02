import NR53.InitLabPeriodDriven
import NR53.DieTable

/-! The change in the number of row axes equals the difference of the two pivot signs. This quantity telescopes through any number of reversals. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Wedge.Spin.Fold
variable {e : Fin n ↪ Fin m} {γ₀ : Fin m → Bool} {L₀ : Set (Fin m)}
  {j₀ : Fin m} {lit : Mem Bool} {κ : Replace.Packet F}
  {xs : List (Slip F (Fin m))} {b₀ : Slip F (Fin m)}
namespace Bound

def tally (γ : Fin n → Bool) (L : Set (Fin n)) :=
  ∑ i ∈ L.toFinset, signs γ i

theorem tally_rows (γ : Fin n → Bool) (L : Set (Fin n)) :
    tally γ L + (L.toFinset.card:ℤ) = 2*(Bands.rows γ L).card := by
  have e : Bands.rows γ L = L.toFinset.filter fun i => γ i = true := by
    ext i
    simp [Bands.rows]
  have g : (L.toFinset.card:ℤ) = ∑ _ ∈ L.toFinset, (1:ℤ) := by simp
  rw [tally,e,g,← sum_add_distrib,card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro i _
  cases e : γ i <;> simp [signs,e]

structure Rebalance (e : Fin n ↪ Fin m) (γ : Fin n → Bool) (L : Set (Fin n)) (j : Fin n)
    (γ₀ : Fin m → Bool) (L₀ : Set (Fin m)) (j₀ : Fin m) : Prop where
  cells : Set.BijOn e L L₀
  signed : tally γ L - 2*signs γ j = tally γ₀ L₀ - 2*signs γ₀ j₀

theorem row_total (q : Rebalance e γ L j γ₀ L₀ j₀) :
    L.toFinset.card = L₀.toFinset.card := by
  apply card_bij (fun i _ => e i)
  · intro i h
    exact Set.mem_toFinset.mpr (q.cells.1 (Set.mem_toFinset.mp h))
  · exact fun i _ k _ f => e.injective f
  intro i w
  obtain ⟨k,h,rfl⟩ := q.cells.2.2 (Set.mem_toFinset.mp w)
  exact ⟨k,Set.mem_toFinset.mpr h,rfl⟩

theorem shifts (q : Rebalance e γ L j γ₀ L₀ j₀)
    (h : Bequest γ₀ H j₀ L₀) : Bequest γ H j L := by
  intro v
  have w : ¬TwoAxes L₀ := by
    have : Nonempty (Fin n) := ⟨j⟩
    rintro ⟨p,r,g⟩
    refine v ⟨Function.invFun e p,Function.invFun e r,fun i m => ?_⟩
    rcases g _ (q.cells.1 m) with x|x <;>
      rw [← x,Function.leftInverse_invFun e.injective i] <;> simp
  have m₁ := q.signed
  have m₂ := row_total q
  have m₃ := tally_rows γ L
  have m₄ := tally_rows γ₀ L₀
  have m₅ := h w
  unfold signs at m₁
  split_ifs at m₁ m₅ ⊢ <;> omega

end Bound

end NR53.Branched.Rescan.Period
