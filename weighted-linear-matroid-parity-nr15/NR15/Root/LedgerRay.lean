import NR15.Root.LedgerWin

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

variable {k₀ d₀ : I → I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

variable {φ₁ : Fin s.1 ≃ ↥(mass e t P)}
variable (w : Shows id P (chosen e) (mass e t P) (weight e) u₁)
    (r₁ : Represents id K S (mass e t P) s φ₁ z₀)
include w r₁

omit w r₁ in
def weights (s : Stack) (u : Sheet F) (K : Grid F) (ref : Mem ℕ) :=
  scatter s (fun _ => 0) (fun i => K i (ref (u.1 (s.2 i)) + 1))

omit w r₁ in
def rays (s : Stack) (u : Sheet F) (z : Vault.Product F) (q : Stack) :=
  weights s u (panel s u z) (target s u z q)

omit w r₁ in
def real (id : I → ℕ) (e : ℕ → Role I F) (r : Mem F) (j : ℕ) :=
  trim (chosen e j) (fun i => r (id i))

omit w r₁ in
theorem real_shows (w : Shows id P (chosen e) (mass e t P) (weight e) u₁) (d : Mem F) :
    Shows id P (chosen e) (mass e t P) (real id e d) (u₁.1,d) :=
  ⟨w.label,fun _ _ _ h => (trim_in h (fun i => d (id i))).symm⟩

variable (a₀ : Ok K h ρ T U R V e t P) (u₀ : Moved K t R V P e v)
    (p₀ : Flush K (mass e t P) B Z) (y₀ : Stack.Lists q P)
    (g₀ : Pointed id (mass e t P) s)
include a₀ u₀ p₀ y₀ g₀

theorem Shows.realized (p : j ∈ P ∩ V) :
    ∃ b : F, b ≠ 0 ∧ real id e (rays s u₁ z₀ q) j = b • v j := by
  obtain ⟨m,b,h,a⟩ := w.scale r₁ a₀ u₀ p₀ y₀ p
  refine ⟨b,h,?_⟩
  rw [← a,real]
  ext l
  by_cases t₁ : l ∈ chosen e j
  · rw [trim_in t₁,trim_in t₁]
    have v₁ : l ∈ mass e t P := Bay.sub_whole (mem_inter.mp p).1 t₁
    obtain ⟨i,y⟩ := φ₁.surjective ⟨l,v₁⟩
    have d : (φ₁ i).val = l := congrArg Subtype.val y
    have s₁ : s.2 i = id l := by rw [r₁.value i,d]
    rw [rays,weights,← s₁,scatter_on g₀.2 i.isLt,s₁,
      (w.label _ v₁ _ (mem_inter.mp p).1).mpr t₁,w.panel_at r₁ m i,d]
  rw [trim_on _ _ _ t₁,trim_on _ _ _ t₁]

omit w r₁ a₀ u₀ p₀ y₀ g₀ in
def sense (s : Stack) (u : Sheet F) (z : Vault.Product F) (d : Mem F) (i : ℕ) :=
  sumAt s (u.1,d) (fun j => -z.2.2 j i)

theorem Shows.probe (p : j ∈ P ∩ V) :
    ∃ b : F, b ≠ 0 ∧ ∀ l ∈ S,
      sense s u₁ z₀ (rays s u₁ z₀ q) (id l) (j+1) = (b • (K *ᵥ v j)) l := by
  obtain ⟨b,h,d⟩ := w.realized r₁ a₀ u₀ p₀ y₀ g₀ p
  refine ⟨b,h,fun l m => ?_⟩
  rw [sense,Represents.at_right r₁ (real_shows w _) (mem_inter.mp p).1 m
    (trim_on _ _) p₀.prior,d,mulVec_smul]

end NR15.Root.Ledger
