import NR15.Root.LedgerShade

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

variable {book : Mem (Ink F)}

def posted (n : ℕ) (q : Stack) (book : Mem (Ink F)) : Sheet F :=
  (fill n q book (fun j _ => j+1) 0,fill n q book (fun j => (book j).2.2) 0)

variable (a₀ : Ok K h ρ T U R V e t P)
    (y₀ : Stack.Lists q P)
    (d : ∀ j ∈ P, Patch id (chosen e j) (weight e j) (book j) n)
    (g : Set.InjOn id S) (r₁ : mass e t P ⊆ S)
include a₀ y₀ d g r₁

omit a₀ y₀ in
theorem covers_iff (m : l ∈ S) (p : j ∈ P) :
    covers (book j) (id l) ↔ l ∈ chosen e j := by
  rw [(d j p).labels]
  exact ⟨fun ⟨x,q,y⟩ => g (r₁ (Bay.sub_whole p q)) m y ▸ q,fun q => ⟨l,q,rfl⟩⟩

theorem written {A : Type} {a : A} {f : ℕ → ℕ → A} (p : j ∈ P) (u : l ∈ chosen e j) :
    fill n q book f a (id l) = f j (id l) := by
  have v := r₁ (Bay.sub_whole p u)
  apply pass_on
  · intro i h z
    have d₁ := y₀.get h
    have h₁ := (covers_iff d g r₁ v d₁).mp z
    have x : q.2 i = j := by
      by_contra e
      exact disjoint_left.mp (a₀.program.dis _ d₁ _ p e) (a₀.selection.sub _ d₁ h₁)
        (a₀.selection.sub _ p u)
    exact ⟨(d _ d₁).fits,by rw [x]⟩
  obtain ⟨i,h,y⟩ := y₀.exists p
  exact ⟨i,h,by rw [y]; exact (covers_iff d g r₁ v p).mpr u⟩

omit a₀ in
theorem absent (u : l ∈ S) (p : ∀ j ∈ P, l ∉ chosen e j) :
    (posted n q book).1 (id l) = 0 := by
  apply pass_off
  intro i h m
  exact p _ (y₀.get h) ((covers_iff d g r₁ u (y₀.get h)).mp m)

theorem assigned (p : j ∈ P) (u : l ∈ chosen e j) :
    (posted n q book).1 (id l) = j+1 :=
  written a₀ y₀ d g r₁ (a:=0) (f:=fun j _ => j+1) p u

theorem posted_valid : Shows id P (chosen e) (mass e t P) (weight e) (posted n q book) := by
  constructor
  · intro l u j p
    refine ⟨?_,assigned a₀ y₀ d g r₁ p⟩
    intro b
    by_cases h : ∃ i ∈ P, l ∈ chosen e i
    · obtain ⟨i,v,m⟩ := h
      rw [assigned a₀ y₀ d g r₁ v m] at b
      obtain rfl := Nat.succ.inj b
      exact m
    push Not at h
    rw [absent y₀ d g r₁ (r₁ u) h] at b
    omega
  intro j p l h
  exact (written a₀ y₀ d g r₁ (a:=0) (f:=fun i => (book i).2.2) p h).trans ((d j p).read _ h)

end NR15.Root.Ledger
