import NR15.Tier.UsMount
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
variable {w : Buffer F} {h : ℕ}

def ambient (X : Set (Fin n)) (g : Fin n → Fin n) (J : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if i ∈ X ∧ j ∈ X ∧ g i = g j then J i j else 0

theorem in_ambient (x : i ∈ X) (y : j ∈ X) (e : g i = g j) :
    ambient X g J i j = J i j := ite_eq_left ⟨x,y,e⟩

theorem test_ambient (b : ambient X g J i j ≠ 0) :
    i ∈ X ∧ j ∈ X ∧ g i = g j ∧ J i j ≠ 0 := by
  by_cases e : i ∈ X ∧ j ∈ X ∧ g i = g j
  · rw [in_ambient e.1 e.2.1 e.2.2] at b
    exact ⟨e.1,e.2.1,e.2.2,b⟩
  exact False.elim (b (ite_eq_right e))

theorem ambient_alt (h : Alt J) : Alt (ambient X g J) := by
  apply Wedge.alt_of_entries
  · intro i
    simp [ambient,h.diagonal]
  intro i j
  by_cases e : i ∈ X ∧ j ∈ X ∧ g i = g j
  · rw [in_ambient e.1 e.2.1 e.2.2,in_ambient e.2.1 e.1 e.2.2.symm]
    exact h.entry _ _
  have l : ¬(j ∈ X ∧ i ∈ X ∧ g j = g i) := fun t => e ⟨t.2.1,t.1,t.2.2.symm⟩
  simp [ambient,e,l]

def signaled (n d : ℕ) (z : Cabinet F) (μ : Mem Bool) (w : Buffer F) : Flip.Board F :=
  (n,Retie.lit n d,rectangle d n fun i j =>
    if μ i && μ j && decide ((Repair.printed z).2.1 i = (Repair.printed z).2.1 j)
    then w.2 i j else 0)

theorem Stored.board (a : Stored w d z τ φ (currentPin n z) X J) (u : Marked X μ)
    (p : Proper n z) (b : Alt J) (c : Graded J (rowBits n d) Bool.not) :
    Flip.Encodes (signaled n d z μ w) (ambient X (currentPin n z) J) (rowBits n d) := by
  refine ⟨rfl,fun i => congrFun (Retie.lit_bits n d) i,?_,ambient_alt b,
    fun i j r => c _ _ (test_ambient r).2.2.2⟩
  intro i j l
  rw [rowBits,decide_eq_true_eq] at l
  dsimp only [signaled]
  rw [rectangle,tab_in _ _ l,tab_in _ _ j.isLt,p,p]
  simp only [Bool.and_eq_true,decide_eq_true_eq,u i,u j,Fin.val_inj,and_assoc,ambient,
    Matrix.of_apply]
  split
  next e => exact a.row i e.1 j e.2.2 l
  exact rfl

def prior (n : ℕ) (z : Cabinet F) (μ : Mem Bool) (w : Buffer F) : Mem ℤ :=
  tab 0 n fun i => if μ i then w.1.1.1 i else z.1.1.1.2 i

def fares (n : ℕ) (z : Cabinet F) (μ : Mem Bool) (w : Buffer F) : Mem ℤ :=
  tab 0 n fun i => if μ i then w.1.1.2 i else z.1.1.1.2 i

def tickets (n : ℕ) (μ : Mem Bool) (w : Buffer F) : Mem ℕ :=
  tab 0 n fun i => if μ i then w.1.2.1 i else i

def book (n d : ℕ) (z : Cabinet F) (μ : Mem Bool) (w : Buffer F) : Tableau F :=
  (signaled n d z μ w,prior n z μ w)

end Intake
end NR53.Repair.Actual.Middle.Veil
