import NR15.Root.LedgerPick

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

theorem Shows.viable (p : j ∈ P) (k₁ : k ∈ P) :
    Ledger.viable s u₁ (panel s u₁ z₀) k j ↔
      trim (chosen e j) (key K (mass e t P) (Bay.stamp P (chosen e) (weight e) ⟨k,k₁⟩)) ≠ 0 := by
  constructor
  · rintro ⟨i,a,b⟩ d
    rw [r₁.value i,w.label _ (φ₁ i).property _ p] at b
    have y := congrFun d (φ₁ i)
    rw [trim_in b] at y
    exact a ((w.panel_at r₁ k₁ i).trans y)
  intro d
  obtain ⟨l,a⟩ := Function.ne_iff.mp d
  have m : l ∈ chosen e j := by_contra fun n => a (trim_on _ _ _ n)
  have u : l ∈ mass e t P := Bay.sub_whole p m
  obtain ⟨i,y⟩ := φ₁.surjective ⟨l,u⟩
  have q : (φ₁ i).val = l := congrArg Subtype.val y
  refine ⟨i,?_,?_⟩
  · rw [w.panel_at r₁ k₁ i,q]
    rwa [trim_in m] at a
  rw [r₁.value i,q,w.label _ u _ p]
  exact m

omit w r₁ in
def target (s : Stack) (u : Sheet F) (z : Vault.Product F) (q : Stack) :=
  sampleKey s u (panel s u z) q

variable (a₀ : Ok K h ρ T U R V e t P) (u₀ : Moved K t R V P e v)
    (p₀ : Flush K (mass e t P) B Z) (y₀ : Stack.Lists q P)
include a₀ u₀ p₀ y₀

theorem Shows.scale (p : j ∈ P ∩ V) :
    let k := target s u₁ z₀ q (j+1)
    ∃ h : k ∈ P, ∃ b : F, b ≠ 0 ∧
      trim (chosen e j) (key K (mass e t P) (Bay.stamp P (chosen e) (weight e) ⟨k,h⟩))
        = b • v j := by
  intro d
  have h := (a₀.screen u₀ p₀).signal (.inl ⟨j,p⟩)
  have u := (mem_inter.mp p).1
  have a : d ∈ P ∧ Ledger.viable s u₁ (panel s u₁ z₀) d j := by
    obtain ⟨⟨k,n⟩,t⟩ := h.1
    exact sample_has y₀ ⟨k,n,(w.viable r₁ u n).mpr t⟩
  exact ⟨a.1,h.2 ⟨d,a.1⟩ ((w.viable r₁ u a.1).mp a.2)⟩

end NR15.Root.Ledger
