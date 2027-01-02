import NR15.Root.HallArmPack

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

variable (d₁ : Arms h ρ S l D₁)
include d₁

theorem pin_order (d : i ∈ Ico a₁ (a₁+D₁.length)) (u₁ : j ∈ Ico a₁ (a₁+D₁.length))
    (p : i < j) :
    ρ (out (pinAt e S l D₁ a₁) i) ≤ ρ (out (pinAt e S l D₁ a₁) j) ∧
      out (pinAt e S l D₁ a₁) j ≠ out (pinAt e S l D₁ a₁) i := by
  rw [out,out,pin_at d,pin_at u₁]
  exact arm_order d₁ d u₁ p

theorem second_pack (d : 0 < D₁.length) :
    Pack K h ρ (.second S l) (Ico a₁ (a₁+D₁.length)) (pinAt e S l D₁ a₁) := by
  refine ⟨⟨_,addr_mem d⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i p; rw [weight,pin_at p]; exact on_axis (at_index d₁ p).1
  · intro i p; rw [pin_at p]; exact ⟨d₁.star,at_index d₁ p⟩
  · intro i p; rw [pin_at p]; rfl
  · intro i p T l' g U v M b; rw [pin_at p] at b; cases b
  · intro i p T l' g U v M b; rw [pin_at p] at b; cases b
  · intro i p T l' m b
    rw [pin_at p] at b
    cases b
    intro j u n
    obtain ⟨k,c,rfl⟩ := List.mem_iff_getElem.mp ((d₁.all _).mpr ⟨u,n⟩)
    refine ⟨_,addr_mem c,pin_addr c,?_,?_⟩
    · intro s
      have y : k < slotIndex a₁ D₁.length i := by
        by_contra! g
        rcases g.eq_or_lt with a|a
        · subst k; exact s.false
        exact s.not_ge (List.pairwise_iff_getElem.mp d₁.order _ _ (slot_lt p) c a).1
      exact (addr_index p).symm.trans_lt (addr_before (slot_lt p) y)
    intro v
    have q : slotIndex a₁ D₁.length i > k := by unfold addr at v; unfold slotIndex; omega
    exact (List.pairwise_iff_getElem.mp d₁.order _ _ c (slot_lt p) q).1
  intro i p j u T l' m x y
  have a : out (pinAt e S l D₁ a₁) i = out (pinAt e S l D₁ a₁) j := by rw [out,out,x,y]
  exact le_antisymm
    (le_of_not_gt (fun q => (pin_order d₁ u p q).2 a))
    (le_of_not_gt (fun q => (pin_order d₁ p u q).2 a.symm))

end NR15.Root.Hall
