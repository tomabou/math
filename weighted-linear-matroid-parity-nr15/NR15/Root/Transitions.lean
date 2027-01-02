import NR15.Root.LogFees

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

def shrink (x : Sheet F) (Z : Finset ℕ) := {x with live := Z}
def join (x : Sheet F) (i j : ℕ) := {x with link := absorb x.link i j}

theorem Good.shrink (p : Good X x) (h : Z ⊆ x.live) : Good X (x.shrink Z) :=
  ⟨⟨p.1.early,fun _ m => p.1.separate _ (h m),p.1.placeholder,p.1.normal,
    p.1.upper,p.1.match_,p.1.via,p.1.untouched⟩,p.2⟩

theorem shrink_ext (h : Z ⊆ x.live) : Extends x (shrink x Z) :=
  ⟨Subset.refl _,h,le_rfl,fun _ _ => rfl,fun _ _ => rfl,.refl _,fun _ _ => rfl,rfl⟩

theorem join_ext (x : Sheet F) (i j : ℕ) : Extends x (x.join i j) :=
  ⟨Subset.refl _,Subset.refl _,le_rfl,fun _ _ => rfl,fun _ _ => rfl,
    Follows.absorb _ _ _,fun _ _ => rfl,rfl⟩

theorem Paper.join (p : Paper X x) (m : i ∈ x.named) : Paper X (x.join i j) := by
  refine ⟨p.early,p.separate,p.placeholder,p.normal,p.upper,p.match_,p.via,?_⟩
  intro k t
  have d : k ≠ i := fun r => t (r ▸ m)
  simp [Sheet.join,absorb,p.untouched _ t,d]

theorem lead_join (_m : i ∈ x.lead) (n : j ∈ x.lead) (d : j < i) :
    (x.join i j).lead = x.lead.erase i := by
  ext k
  simp only [lead,leaders,Sheet.join,absorb,mem_image,mem_erase]
  constructor
  · rintro ⟨l,t,rfl⟩
    split
    · exact ⟨d.ne,mem_image.mp n⟩
    next y => exact ⟨y,_,t,rfl⟩
  rintro ⟨w,l,t,rfl⟩
  exact ⟨l,t,by simp [w]⟩

theorem lead_card (m : i ∈ x.lead) (n : j ∈ x.lead) (d : j < i) :
    (x.join i j).lead.card + 1 = x.lead.card := by
  rw [lead_join m n d]
  exact card_erase_add_one m

theorem account_join (m : i ∈ x.lead) (n : j ∈ x.lead) (d : j < i) :
    (x.join i j).account + 2 * x.black i = x.account := by
  change 2 * (∑ l ∈ (x.join i j).lead, x.black l) + (∑ l ∈ x.named,
    if (x.expression l).2.2 = 0 then 0 else x.black l) + 2 * x.black i =
    2 * (∑ l ∈ x.lead, x.black l) + _
  rw [lead_join m n d]
  have e := add_sum_erase x.lead x.black m
  omega

end Sheet
end Symbol
end NR15.Root.Flag
