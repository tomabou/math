import NR15.Root.StockSettle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

open Hall
variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n m : ℕ}

abbrev Sheet (F : Type) := Mem ℕ × Mem F

def addAt (j : ℕ) (w : F) (u : Mem F) := store u j (u j + w)
def gather (s : Stack) (y : Sheet F) (x : ℕ → F) :=
  NR53.scan (fun _ => 0) (fun i u => addAt (y.1 (s.2 i)) (x i * y.2 (s.2 i)) u)
def sumAt (s : Stack) (y : Sheet F) (x : ℕ → F) := gather s y x s.1

theorem gathered {u : Sheet F} {a : ℕ → F} :
    gather s u a n i =
      ∑ j ∈ range n, if u.1 (s.2 j) = i then a j * u.2 (s.2 j) else 0 := by
  induction n with
  | zero => simp [gather,NR53.scan]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    change addAt _ _ (gather s u a n) _ = _
    rw [addAt]
    split
    next h => rw [← h,store_same]
    next h => rw [store_other _ _ (Ne.symm h),add_zero]

theorem sumAt_eq {u : Sheet F} {a : ℕ → F} :
    sumAt s u a i =
      ∑ j : Fin s.1, a j * (if u.1 (s.2 j) = i then u.2 (s.2 j) else 0) := by
  rw [sumAt,gathered,Fin.sum_univ_eq_sum_range
    (fun j => a j * if u.1 (s.2 j) = i then u.2 (s.2 j) else 0)]
  apply sum_congr rfl
  intro j _
  split <;> simp

structure Shows (id : I → ℕ) (P : Finset ℕ) (D : ℕ → Finset I)
    (Q : Finset I) (f : ℕ → I → F) (u : Sheet F) : Prop where
  label : ∀ i ∈ Q, ∀ j ∈ P, u.1 (id i) = j+1 ↔ i ∈ D j
  value : ∀ j ∈ P, ∀ i ∈ D j, u.2 (id i) = f j i

variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

theorem Shows.entry (w : Shows id P D₂ Q f₁ u₁) (p : j ∈ P) (h : l ∈ Q) :
    (if u₁.1 (id l) = j+1 then u₁.2 (id l) else 0) = trim (D₂ j) (f₁ j) l := by
  split
  next z =>
    have m := (w.label _ h _ p).mp z
    rw [trim_in m,w.value _ p _ m]
  next z =>
    exact (trim_on _ _ _ (mt (w.label _ h _ p).mpr z)).symm

theorem Shows.read (w : Shows id P D₂ Q f₁ u₁) (p : j ∈ P)
    (r : Vault.Ordered id Q s φ) {a : ℕ → F} {b : ↥Q → F}
    (e : ∀ i : Fin s.1, a i = b (φ i)) :
    sumAt s u₁ a (j+1) = b ⬝ᵥ Schur.cut Q (trim (D₂ j) (f₁ j)) := by
  rw [sumAt_eq,dotProduct,← Equiv.sum_comp φ]
  exact sum_congr rfl fun i _ => by
    rw [e i,r.value i,w.entry p (φ i).property]
    rfl

end NR15.Root.Ledger
