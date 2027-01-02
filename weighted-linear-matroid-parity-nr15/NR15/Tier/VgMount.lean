import NR15.Tier.VfMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


def trimmed (xs : List (Slip F (Fin n))) := broad (Spin.Fold.fold xs)

theorem inserts_tally (i : Fin n) (ys : List (Slip F (Fin n))) (c : Slip F (Fin n)) :
    tally i (broad (Spin.Fold.insert c ys)) ≤
      tally i (broad ys) + (if i ∈ c.domain then 1 else 0) ∧
    tally i (broad ys) ≤ tally i (broad (Spin.Fold.insert c ys)) := by
  cases ys with
  | nil =>
    simp only [Spin.Fold.insert,broad,List.filter_cons,List.filter_nil,tally]
    split <;> simp [tally]
  | cons b zs =>
    rw [Spin.Fold.insert]
    split
    · simp only [broad,List.filter_cons,tiny,Fold.joined]
      split <;> simp [tally]
    simp only [broad,List.filter_cons]
    split <;> simp [tally]

theorem tally_le (xs : List (Slip F (Fin n))) (i : Fin n) :
    tally i (trimmed xs) ≤ tally i xs := by
  induction xs with
  | nil => exact le_rfl
  | cons c xs ih =>
    exact (inserts_tally i _ c).1.trans (Nat.add_le_add_right ih _)

theorem Safe.tally_eq (w : Safe n κ d₀) (u : Read (orderTag n κ) 0 xs)
    (v : tally i xs ≤ d₀ i) : tally i (trimmed xs) = tally i xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have q := u
    rw [Read] at q
    rw [tally] at v ⊢
    have t := ih q.2 (by omega)
    by_cases h : i ∈ c.domain
    · rw [ite_eq_left h] at v ⊢
      obtain ⟨g,s⟩ := w.stays u (keyed u h v)
      rw [trimmed,s]
      have l : broad (c :: Spin.Fold.fold xs) = c :: trimmed xs := by
        simp [broad,trimmed,tiny,g]
      rw [l,tally,t,ite_eq_left h]
    rw [ite_eq_right h,add_zero,← t]
    have g := inserts_tally i (Spin.Fold.fold xs) c
    rw [ite_eq_right h,add_zero] at g
    exact le_antisymm g.1 g.2

theorem peel_before (u : Read (orderTag n κ) 0 (ys ++ xs)) :
    Read (orderTag n κ) 0 xs := (read_append.mp u).2

theorem Safe.layer (w : Safe n κ d₀) (u : Read (orderTag n κ) 0 (ys ++ a₀::xs))
    (v : Protected n κ d₀ xs.length) :
    ∃ zs, Spin.Fold.fold (ys ++ a₀::xs) = zs ++ a₀ :: Spin.Fold.fold xs ∧
      (ys ≠ [] → zs ≠ []) := by
  induction ys with
  | nil => exact ⟨[],(w.stays u v).2,fun g => (g rfl).elim⟩
  | cons c ys ih =>
    have q := u
    rw [List.cons_append,Read] at q
    obtain ⟨zs,m,p⟩ := ih q.2
    rw [List.cons_append,Spin.Fold.fold,m]
    cases zs with
    | nil =>
      have h := not_not.mp (mt p (not_not.mpr rfl))
      subst ys
      exact ⟨[c],by rw [List.nil_append,Spin.Fold.insert,ite_eq_right (w.separate u v)];rfl,
        by simp⟩
    | cons d zs =>
      rw [List.cons_append,Spin.Fold.insert]
      split
      · exact ⟨Fold.joined c d :: zs,rfl,by simp⟩
      exact ⟨c::d::zs,rfl,by simp⟩

end Prefixes
end NR53.Repair.Actual.Middle.Veil
