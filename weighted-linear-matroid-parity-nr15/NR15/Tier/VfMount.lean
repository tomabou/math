import NR15.Tier.VeMount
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
open NR53.Wedge.Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


def tally (i : Fin n) : List (Slip F (Fin n)) → ℕ
  | [] => 0
  | s::xs => tally i xs + if i ∈ s.domain then 1 else 0

theorem tallied (x : Read (orderTag n κ) 0 xs) (i : Fin n) :
    Glass.depth κ i.val xs.length = tally i xs := by
  induction xs with
  | nil => simp [Glass.depth,tally]
  | cons c xs ih =>
    rw [Read,Nat.zero_add,has_note] at x
    have q : Glass.has κ i.val xs.length = true ↔ i ∈ c.domain := x.1.2.area i
    rw [List.length_cons,Glass.depth_succ,ih x.2,tally,if_congr q rfl rfl]

def Protected (n : ℕ) (κ : Replace.Packet F) (d₀ : Fin n → ℕ) (k : ℕ) :=
  ∃ i ∈ Old.area n κ k, mountSlot κ i k ≤ d₀ i

structure Safe (n : ℕ) (κ : Replace.Packet F) (d₀ : Fin n → ℕ) : Prop where
  wide : ∀ k < κ.1, Protected n κ d₀ k → ¬ Tiny (Old.area n κ k)
  alone : ∀ k, k+1 < κ.1 → Protected n κ d₀ k → Old.area n κ k = Old.area n κ (k+1) →
    (κ.2.1.2 k).1 = (κ.2.1.2 (k+1)).1 → False

theorem keyed (u : Read (orderTag n κ) 0 (a₀ :: xs)) (x : i ∈ a₀.domain)
    (v : tally i xs < d₀ i) : Protected n κ d₀ xs.length := by
  rw [Read,Nat.zero_add,has_note] at u
  refine ⟨i,(u.1.2.area i).mpr x,?_⟩
  rw [mountSlot,tallied u.2]
  exact v

theorem Safe.separate (w : Safe n κ d₀) (u : Read (orderTag n κ) 0 (a₀ :: b₀ :: xs))
    (h : Protected n κ d₀ xs.length) : ¬ Joins a₀ b₀ := by
  rw [Read,Nat.zero_add,has_note,List.length_cons,Read,Nat.zero_add,has_note] at u
  intro t
  have p : Old.area n κ xs.length = b₀.domain := Set.ext u.2.1.2.area
  have q : Old.area n κ (xs.length+1) = a₀.domain := Set.ext u.1.2.area
  exact w.alone _ u.1.1 h (p.trans (t.2.symm.trans q.symm))
    (u.2.1.2.pin.trans ((congrArg Fin.val t.1.symm).trans u.1.2.pin.symm))

theorem Safe.stays (w : Safe n κ d₀) (u : Read (orderTag n κ) 0 (a₀ :: xs))
    (x : Protected n κ d₀ xs.length) :
    ¬ Tiny a₀.domain ∧ Spin.Fold.fold (a₀::xs) = a₀ :: Spin.Fold.fold xs := by
  have v := u
  rw [Read,Nat.zero_add,has_note] at v
  have e : Old.area n κ xs.length = a₀.domain := Set.ext v.1.2.area
  refine ⟨e ▸ w.wide _ v.1.1 x,?_⟩
  rw [Spin.Fold.fold]
  cases b : Spin.Fold.fold xs with
  | nil => rfl
  | cons c ys =>
    rw [Spin.Fold.insert]
    split
    · rename_i y
      obtain ⟨a,zs,rfl,t,s⟩ := Pine.heads b
      obtain ⟨i,q,h⟩ := x
      have d : Old.area n κ zs.length = a.domain := by
        rw [Read,Nat.zero_add,has_note] at v
        exact Set.ext v.2.1.2.area
      have f := y.2.trans s.symm
      have g : i ∈ Old.area n κ zs.length := by rw [d,← f,← e];exact q
      have p := Charted.strict (show zs.length < (a :: zs).length from Nat.lt_succ_self _) g
      exact (w.separate u ⟨_,g,p.le.trans h⟩ ⟨y.1.trans t.symm,f⟩).elim
    rfl

end Prefixes
end NR53.Repair.Actual.Middle.Veil
