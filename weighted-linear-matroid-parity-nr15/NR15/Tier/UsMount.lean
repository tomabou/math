import NR15.Tier.UrMount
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

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

namespace Intake
abbrev Buffer (F : Type) := ((Mem ℤ × Mem ℤ) × (Mem ℕ × Mem ℕ)) × Grid F
variable {w : Buffer F} {h : ℕ}

def selected (y : Cabinet F) (w : Buffer F) : ℕ → Mem Bool
  | 0 => fun _ => false
  | i+1 => if w.1.1.1 i = w.1.1.2 i then selected y w i
    else store (selected y w i) ((Repair.printed y).2.1 i) true

def active (n : ℕ) (y : Cabinet F) (w : Buffer F) : Mem Bool :=
  tab false n fun i => selected y w n ((Repair.printed y).2.1 i)

def chosen (g : Fin n → Fin n) (π p : Fin n → ℤ) : Set (Fin n) :=
  {i | ∃ j, π j ≠ p j ∧ g j = g i}

structure Stored (w : Buffer F) (d : ℕ) (z : Cabinet F) (τ : Account n) (φ g : Fin n → Fin n)
    (X : Set (Fin n)) (J : Matrix (Fin n) (Fin n) F) : Prop where
  previous : ∀ i : Fin n, w.1.1.1 i.val = leafPrice n z i
  next : ∀ i : Fin n, w.1.1.2 i.val = τ.base i
  names : ∀ i ∈ X, w.1.2.1 i.val = (τ.root i).val
  mates : ∀ i ∈ X, w.1.2.2 i.val = (φ i).val
  row : ∀ i ∈ X, ∀ j, g i = g j → i.val < d → w.2 i.val j.val = J i j

theorem in_selected (y : Cabinet F) (w : Buffer F) (k q : ℕ) :
    selected y w k q = true ↔
      ∃ j < k, w.1.1.1 j ≠ w.1.1.2 j ∧ (Repair.printed y).2.1 j = q := by
  induction k with
  | zero => simp [selected]
  | succ k ih =>
    rw [selected]
    by_cases e : w.1.1.1 k = w.1.1.2 k
    · rw [ite_eq_left e,ih]
      exact ⟨fun ⟨j,l,t⟩ => ⟨j,l.trans (Nat.lt_succ_self _),t⟩,
        fun ⟨j,l,t⟩ => ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ l)
          (fun f => t.1 (f.symm ▸ e)),t⟩⟩
    rw [ite_eq_right e,store]
    by_cases d : (Repair.printed y).2.1 k = q
    · exact iff_of_true (ite_eq_left d.symm) ⟨k,Nat.lt_succ_self _,e,d⟩
    rw [ite_eq_right (Ne.symm d),ih]
    exact ⟨fun ⟨j,l,t⟩ => ⟨j,l.trans (Nat.lt_succ_self _),t⟩,
      fun ⟨j,l,t⟩ => ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ l)
        (fun f => d (f ▸ t.2)),t⟩⟩

theorem Stored.marked (a : Stored w d z τ φ (currentPin n z) X J) (p : Proper n z) :
    Marked (chosen (currentPin n z) (leafPrice n z) τ.base) (active n z w) := by
  intro i
  rw [active,tab_in _ _ i.isLt,in_selected,p]
  constructor
  · rintro ⟨j,l,t,h⟩
    let k : Fin n := ⟨j,l⟩
    refine ⟨k,?_,Fin.ext ((p k).symm.trans h)⟩
    rwa [← a.previous,← a.next]
  rintro ⟨j,t,h⟩
  exact ⟨j.val,j.isLt,by rwa [a.previous,a.next],(p j).trans (congrArg Fin.val h)⟩

end Intake
end NR53.Repair.Actual.Middle.Veil
