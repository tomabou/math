import NR15.Root.LedgerView

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

open Board (paintAll paintOn)

theorem paint_post {Y : Type} {f : ℕ → Bool × ℕ × Y} {d : Mem Y} {b : Y → Prop}
    (good : ∀ i < n, (f i).1 = true → (f i).2.1 = k → b (f i).2.2)
    (hit : b (d k) ∨ ∃ i < n, (f i).1 = true ∧ (f i).2.1 = k) :
    b (paintAll f d n k) := by
  induction n with
  | zero => change b (d k); simpa using hit
  | succ n ih =>
    change b (paintOn (f n) (paintAll f d n) k)
    by_cases h : (f n).1 = true ∧ (f n).2.1 = k
    · rw [paintOn,ite_eq_left h.1,h.2,store_same]
      exact good n (Nat.lt_succ_self n) h.1 h.2
    have t : paintOn (f n) (paintAll f d n) k = paintAll f d n k := by
      rw [paintOn]
      split
      next e => exact store_other _ _ (Ne.symm fun u => h ⟨e,u⟩)
      rfl
    rw [t]
    apply ih (fun i hi => good i (by omega))
    rcases hit with x|⟨i,hi,a,b⟩
    · exact .inl x
    have : i ≠ n := by rintro rfl; exact h ⟨a,b⟩
    exact .inr ⟨i,by omega,a,b⟩

def event (s : Stack) (u : Sheet F) (K : Grid F) (k i : ℕ) :=
  (decide (K i (k+1) ≠ 0),u.1 (s.2 i),k)
def seek (s : Stack) (u : Sheet F) (K : Grid F) (q : Stack) :=
  NR53.scan (fun _ => 0) (fun i a => paintAll (event s u K (q.2 i)) a s.1)

def sampleKey (s : Stack) (u : Sheet F) (K : Grid F) (q : Stack) :=
  seek s u K q q.1

def viable (s : Stack) (u : Sheet F) (K : Grid F) (k j : ℕ) :=
  ∃ i : Fin s.1, K i (k+1) ≠ 0 ∧ u.1 (s.2 i) = j+1

variable {g₀ : Grid F}

theorem seek_has (y : Stack.Lists q P) (e : n ≤ q.1)
    (u : ∃ i < n, viable s u₁ g₀ (q.2 i) j) :
    let k := seek s u₁ g₀ q n (j+1)
    k ∈ P ∧ viable s u₁ g₀ k j := by
  induction n with
  | zero => simp at u
  | succ n ih =>
    let p := fun k => k ∈ P ∧ viable s u₁ g₀ k j
    change p (paintAll (event s u₁ g₀ (q.2 n)) (seek s u₁ g₀ q n) s.1 (j+1))
    apply paint_post (b:=p)
    · intro i hi h a
      exact ⟨y.get e,⟨i,hi⟩,of_decide_eq_true h,a⟩
    obtain ⟨i,hi,h⟩ := u
    by_cases b : i = n
    · subst i
      obtain ⟨l,h,m⟩ := h
      exact .inr ⟨_,l.isLt,decide_eq_true h,m⟩
    exact .inl (ih (by omega) ⟨i,by omega,h⟩)

theorem sample_has (y : Stack.Lists q P) (u : ∃ k ∈ P, viable s u₁ g₀ k j) :
    let k := sampleKey s u₁ g₀ q (j+1)
    k ∈ P ∧ viable s u₁ g₀ k j := by
  obtain ⟨k,v,w⟩ := u
  obtain ⟨i,m,rfl⟩ := y.exists v
  exact seek_has y le_rfl ⟨i,m,w⟩

end NR15.Root.Ledger
