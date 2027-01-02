import NR15.Tier.NaSpread
import NR15.Tier.HlCells
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log NR15.Radius
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {κ κ' : Replace.Packet F} {κ₀ : Replace.Packet F} {μ : Fin n → Prop} {ν : Fin m → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


structure Alike (κ κ' : Replace.Packet F) (μ : Fin n → Prop) : Prop where
  size : κ.1 = κ'.1
  flags : ∀ k < κ.1, ∀ i : Fin n,
    (κ.2.1.2 k).2.2.2.2 i.val = (κ'.2.1.2 k).2.2.2.2 i.val
  same : ∀ k < κ.1, (¬∃ i, μ i ∧ (κ.2.1.2 k).2.2.2.2 i.val = true) →
    step n κ k = step n κ' k

theorem Alike.agree (h : Alike κ κ' μ) (a : k < κ.1) :
    flagged κ μ k ↔ flagged κ' μ k := by
  apply exists_congr
  intro i
  change ((κ.2.1.2 k).2.2.2.2 i.val = true ∧ μ i) ↔
    ((κ'.2.1.2 k).2.2.2.2 i.val = true ∧ μ i)
  rw [h.flags _ a i]

def uncharged (κ : Replace.Packet F) (μ : Fin n → Prop) (k : ℕ) :=
  chain (step n κ) (fun i => ¬flagged κ μ i) k

theorem Alike.untouched (h : Alike κ κ' μ) (a : k ≤ κ.1) :
    uncharged κ μ k = uncharged κ' μ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have c : k < κ.1 := a
    have p := ih c.le
    unfold uncharged at *
    rw [Filtered.chain,Filtered.chain,p]
    by_cases v : flagged κ μ k
    · rw [ite_eq_right (not_not.mpr v),ite_eq_right (not_not.mpr ((h.agree c).mp v))]
    rw [ite_eq_left v,ite_eq_left (mt (h.agree c).mpr v),h.same _ c]
    rintro ⟨i,m,y⟩
    exact v ⟨i,y,m⟩

theorem Orderly.factor (h : Orderly n κ) (μ : Fin n → Prop) :
    full n κ 0 κ.1 = uncharged κ μ κ.1 * marked κ μ 0 κ.1 := by
  simp only [full,uncharged,marked,Nat.zero_add]
  have r := Filtered.split (m:=κ.1) (step n κ) (fun k => ¬flagged κ μ k)
  simp only [not_not] at r
  apply r
  intro k d u j s e
  rcases h.monotone j k s d with p|p
  · obtain ⟨i,w,b⟩ := e
    exact (u ⟨i,p w,b⟩).elim
  exact (h.localAt _ d).comm (h.localAt _ (s.trans d)) p

theorem Orderly.markedUnit (h : Orderly n κ) (μ : Fin n → Prop) :
    IsUnit (marked κ μ 0 κ.1) := by
  simp only [marked,Nat.zero_add]
  exact Filtered.unit fun k a _ => h.unit _ a

end NR15.Reel
