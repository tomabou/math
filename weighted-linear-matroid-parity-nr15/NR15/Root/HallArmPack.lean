import NR15.Root.HallFirstPack

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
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


variable {e' : ℕ → Role I F} {q : Section I F}

open Carrier
variable {a₁ n p : ℕ} {D₁ : List I}

def pinAt (e : ℕ → Role I F) (S : Finset I) (l : I) (D : List I)
    (a k : ℕ) : Role I F :=
  if h : k ∈ Ico a (a+D.length) then
    .second S l (D[slotIndex a D.length k]'(slot_lt h))
  else e k

theorem pin_earlier (p : k < a₁) :
    pinAt e S l D₁ a₁ k = e k := dite_eq_right fun u => p.not_ge (mem_Ico.mp u).1

theorem pin_addr (d : k < D₁.length) :
    pinAt e S l D₁ a₁ (addr a₁ D₁.length k) = .second S l D₁[k] := by
  simp only [pinAt,dite_eq_left (addr_mem d),slotIndex_addr d]

theorem pin_at (d : i ∈ Ico a₁ (a₁+D₁.length)) :
    pinAt e S l D₁ a₁ i =
      .second S l (D₁[slotIndex a₁ D₁.length i]'(slot_lt d)) :=
  dite_eq_left d

variable (d₁ : Arms h ρ S l D₁)
include d₁

theorem at_index (d : i ∈ Ico a₁ (a₁+D₁.length)) :
    let y := D₁[slotIndex a₁ D₁.length i]'(slot_lt d)
    y ∈ S ∧ y ≠ l := (d₁.all _).mp (List.getElem_mem _)

theorem arm_order (d : i ∈ Ico a₁ (a₁+D₁.length)) (u₁ : j ∈ Ico a₁ (a₁+D₁.length))
    (p : i < j) :
    let y := D₁[slotIndex a₁ D₁.length i]'(slot_lt d)
    let z := D₁[slotIndex a₁ D₁.length j]'(slot_lt u₁)
    ρ y ≤ ρ z ∧ z ≠ y := by
  apply List.pairwise_iff_getElem.mp d₁.order _ _ (slot_lt u₁) (slot_lt d)
  obtain ⟨_,_⟩ := mem_Ico.mp u₁
  unfold slotIndex; omega

end NR15.Root.Hall
