import NR15.Root.HallStamps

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

theorem first_pack (p : Section.Cert K h (.first S l f))
    (w : Normal K h S f ρ L) (u₀ : On S f) (t₀ : 0 < L.length) :
    Pack K h ρ (.first S l f) (Ico a₁ (a₁+L.length)) (stamp e S l f L a₁) := by
  refine ⟨⟨_,addr_mem t₀⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i d; rw [weight,stamp_at d]; exact u₀
  · intro i d; rw [stamp_at d]
    refine ⟨p,?_⟩
    rw [← List.drop_eq_getElem_cons (slot_lt d),List.take_append_drop]
    exact w
  · intro i d; rw [stamp_at d]; rfl
  · intro i d T l' g U v M b
    rw [stamp_at d] at b
    cases b
    intro x y
    obtain ⟨k,s,rfl⟩ := List.mem_iff_getElem.mp y
    rw [List.length_take] at s
    have c₀ := lt_of_lt_of_le s (min_le_right _ _)
    have c₁ := lt_of_lt_of_le s (min_le_left _ _)
    refine ⟨_,addr_mem c₀,?_,L.take k,L.drop (k+1),?_⟩
    · exact (addr_index d).symm.trans_lt (addr_before (slot_lt d) c₁)
    rw [List.getElem_take,stamp_addr c₀]

  · intro i d T l' g U v M b
    rw [stamp_at d] at b
    cases b
    have z := Nat.sub_lt t₀ (show 0 < 1 by decide)
    refine ⟨_,addr_mem z,L.take (L.length-1),L[L.length-1],?_⟩
    rw [stamp_addr z,List.drop_eq_nil_of_le (by omega)]
  · intro i d T l' m b
    rw [stamp_at d] at b
    cases b
  intro i d j y T l' m b
  rw [stamp_at d] at b
  cases b

end NR15.Root.Hall
