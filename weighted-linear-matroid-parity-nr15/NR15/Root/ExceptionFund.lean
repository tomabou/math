import NR15.Root.Savings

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


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

def minor (X : Finset ℕ) (x : Sheet F) (c : Bool) : Finset ℕ :=
  x.lead.filter fun l => l < ceiling X ∧ x.ink l = c

def fund (X : Finset ℕ) (x : Sheet F) (k : ℕ) (c : Bool) :=
  2 * (minor X x c).card + if x.ink (x.link k) = c then 0 else 1

structure Flux (X : Finset ℕ) (x y : Sheet F) (k : ℕ) : Prop where
  start : Good X x
  last : Good X y
  ext : Extends x y
  sub : y.lead ⊆ x.lead
  tip : k ∈ x.named
  small : k < ceiling X

variable (p₀ : Flux X x y k) {β : Bool}
include p₀

theorem Flux.old (t : i ∈ y.lead) : y.ink i = x.ink i :=
  p₀.ext.mono _ (p₀.start.2.leaders_iff.mp (p₀.sub t)).1

theorem Flux.head : y.ink (y.link k) = x.ink (y.link k) :=
  p₀.old (p₀.last.2.self_mem (p₀.ext.sub p₀.tip))

theorem Flux.subset (β : Bool) : minor X y β ⊆ minor X x β := by
  intro i m
  obtain ⟨t,q,w⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨p₀.sub t,q,(p₀.old t).symm.trans w⟩

theorem Flux.drop (m : i ∈ minor X x β) (d : i ∉ y.lead) :
    fund X y k β < fund X x k β := by
  have t := card_lt_card (ssubset_iff_of_subset (p₀.subset β) |>.mpr
    ⟨i,m,fun h => d (mem_filter.mp h).1⟩)
  unfold fund
  split <;> split <;> omega

theorem Flux.keep (m : i ∈ minor X x β) (l : fund X x k β ≤ fund X y k β) :
    i ∈ y.lead := by
  by_contra t
  exact l.not_gt (p₀.drop m t)

theorem Flux.equal (u : x.link k ∈ y.lead) : y.link k = x.link k :=
  (p₀.ext.merge _ _ (p₀.start.2.fixed _ p₀.tip)).symm.trans
    (p₀.last.2.leaders_iff.mp u).2

theorem Flux.enter (l : fund X x k β ≤ fund X y k β)
    (t : x.ink (x.link k) = β ∨ x.ink (y.link k) = β) :
    y.link k = x.link k := by
  by_cases s : x.ink (x.link k) = β
  · exact p₀.equal (p₀.keep (mem_filter.mpr ⟨p₀.start.2.self_mem p₀.tip,
      (p₀.start.all _).trans_lt p₀.small,s⟩) l)
  have e := p₀.head.trans (t.resolve_left s)
  rw [fund,fund,if_neg s,if_pos e] at l
  have q := card_le_card (p₀.subset β)
  omega

theorem Flux.le (β : Bool) : fund X y k β ≤ fund X x k β := by
  have a := card_le_card (p₀.subset β)
  by_contra! b
  by_cases t : x.ink (x.link k) = β
  · have d := p₀.enter b.le (.inl t)
    rw [fund,fund,p₀.head,d] at b; omega
  rw [fund,fund,if_neg t] at b
  split at b <;> omega

omit p₀ in
theorem Flux.from_course (v : Course X D x J y L) (m : k ∈ x.named) (b : k < ceiling X) :
    Flux X x y k :=
  ⟨v.start.1,v.done,v.ext,v.sub,m,b⟩

end Sheet
end Symbol
end NR15.Root.Flag
