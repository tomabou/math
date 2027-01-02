import NR15.Root.LedgerPen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

variable {mask : Mem Bool} {r₀ : ℕ → ℕ}

def Formal (H : Finset ℕ) (r : ℕ → ℕ) (m : Mem Bool) :=
  (∀ i ∈ H, m i = true) ∧ (∀ i ∈ H, r i ≠ i → m (r i) = false)

def chosenRows (s : Stack) (m : Mem Bool) := Spine.picked s m

theorem from_gate (a : Gate.Entries P s) : Stack.Lists s P := by
  refine ⟨?_,a.card.symm⟩
  ext i
  simpa [support] using (a.mem i).symm

theorem available (a : Gate.Entries (Pipe.plus r₀ P) s)
    (x : P ⊆ H) (y : Formal H r₀ mask) : Stack.Lists (chosenRows s mask) P := by
  have h : (Pipe.plus r₀ P).filter (fun i => mask i = true) = P := by
    ext i
    simp only [mem_filter,Pipe.mem_plus]
    refine ⟨?_,fun p => ⟨.inl p,y.1 _ (x p)⟩⟩
    rintro ⟨p|⟨j,u,rfl⟩,v⟩
    · exact p
    by_cases z : r₀ j = j
    · rwa [z]
    rw [y.2 _ (x u) z] at v
    contradiction
  exact h ▸ Chain.take_lists (from_gate a) mask

theorem time_cut (a : Gate.Entries (Pipe.plus r₀ P) s)
    (y : Stack.Lists q P) : s.1 ≤ 2*q.1 := by
  rw [← a.card,y.2,two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

theorem quick_chosen :
    Quick F (fun x : Stack × Mem Bool => x.1.1) (fun x => chosenRows x.1 x.2) :=
  Stack.paid_take _ Fixed.left
    (show Fixed F (fun x : (Stack × Mem Bool) × ℕ => x.1.2 x.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

end NR15.Root.Ledger
