import NR15.Root.HallSurface
import NR15.Root.Carrier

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

def slotIndex (a n k : ℕ) := (a+n) - (k+1)

theorem slotIndex_addr (d : k < n) : slotIndex a₁ n (addr a₁ n k) = k := by
  unfold addr slotIndex; omega

theorem addr_index (d : i ∈ Ico a₁ (a₁+n)) : addr a₁ n (slotIndex a₁ n i) = i := by
  obtain ⟨_,_⟩ := mem_Ico.mp d
  unfold addr slotIndex; omega

theorem addr_mem (d : k < n) : addr a₁ n k ∈ Ico a₁ (a₁+n) :=
  mem_Ico.mpr ⟨addr_lo,addr_hi d⟩

theorem slot_lt (d : i ∈ Ico a₁ (a₁+n)) : slotIndex a₁ n i < n := by
  obtain ⟨_,_⟩ := mem_Ico.mp d
  unfold slotIndex; omega

theorem addr_before (d : j < n) (q : k < j) :
    addr a₁ n j < addr a₁ n k := by unfold addr; omega

theorem addr_sum (a : ℕ) : addr (a+a₁) n j = a + addr a₁ n j := by unfold addr; omega

def stamp (e : ℕ → Role I F) (S : Finset I) (l : I) (f : I → F)
    (L : Flag.Sequence I F) (a k : ℕ) : Role I F :=
  if h : k ∈ Ico a (a+L.length) then
    let j := slotIndex a L.length k
    .first S l f (L.take j) (L[j]'(slot_lt h)) (L.drop (j+1))
  else e k

theorem stamp_earlier (p : k < a₁) :
    stamp e S l f L a₁ k = e k := dif_neg fun u => p.not_ge (mem_Ico.mp u).1

theorem stamp_addr (d : k < L.length) :
    stamp e S l f L a₁ (addr a₁ L.length k) =
      .first S l f (L.take k) L[k] (L.drop (k+1)) := by
  simp only [stamp,dif_pos (addr_mem d),slotIndex_addr d]

theorem stamp_at (d : i ∈ Ico a₁ (a₁+L.length)) :
    stamp e S l f L a₁ i =
      .first S l f (L.take (slotIndex a₁ L.length i))
        (L[slotIndex a₁ L.length i]'(slot_lt d)) (L.drop (slotIndex a₁ L.length i+1)) :=
  dif_pos d

end NR15.Root.Hall
