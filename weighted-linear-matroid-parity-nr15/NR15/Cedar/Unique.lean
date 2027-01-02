import NR15.Cedar.Blank

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {hh : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote

open NR53.Wedge.Spin
variable {θ : Bool} {α : Spin.Structure (Fin n)} {π σ : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {x' : Refill.File F}
open NR53.Branched.Restitch
variable {e : Fin m ↪ Fin n} {G : Set (Fin n)} {ρ : ℕ → Fin n → ℕ}

def Distinct (n : ℕ) (f : Replace.Packet F) :=
  ∀ k < f.1, ∀ l < f.1, Old.area n f k = Old.area n f l →
    (f.2.1.2 k).1 = (f.2.1.2 l).1 → k = l

def Unique (z : Depot F) :=
  ∀ (n : ℕ) [NeZero n], z.1.1.1.1.1 = n → Distinct n (initialArchive z)


theorem uniq_blank {z : Depot F} (h : ∀ i < z.1.1.1.1.1, (z.2 i).2.1 = 0) :
    Unique z := by
  intro n _ _ k a
  suffices (initialArchive z).1 = 0 by omega
  have d : pending (unroll z) = false := by
    by_contra! e
    obtain ⟨i,o,_⟩ := priority (n:=z.1.1.1.1.1) (z:=unroll z) rfl (Bool.eq_true_of_not_eq_false e)
    have y := ((group_iff (z:=unroll z) rfl).mp o).1
    exact (Nat.lt_irrefl 0) ((of_decide_eq_true y).trans_eq (h _ i.isLt))
  rw [initialArchive,Collect.extract,Collect.result,Collect.done d]
  rfl


end NR15.Cedar
