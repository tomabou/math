import NR15.Root.ExceptionFund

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

variable {J₁ J₂ J₃ : Net.Plan}

variable (p₀ : Event X D x J y L i j z M)
include p₀

theorem Event.flow (h : i < ceiling X) :
    Flux X y z i :=
  ⟨p₀.prior.done,p₀.after,p₀.ext,p₀.advance.test.lead,p₀.hub,h⟩

theorem Event.mark : y.link j = j := by
  rcases p₀.arm.arm with h|h
  · exact (p₀.prior.done.2.leaders_iff.mp (p₀.soon h).1).2
  exact p₀.prior.done.1.untouched _ (p₀.issued.away (p₀.issued.live ▸ h.2) p₀.prior.script.grow)

theorem Event.clear (h : i < ceiling X) (q : fund X y i (y.ink j) ≤ fund X z i (y.ink j)) :
    Clear y z j (y.link i) := by
  have b := p₀.flow h
  constructor
  · intro l m d u
    by_cases v : l < ceiling X
    · exact b.keep (mem_filter.mpr ⟨m,v,u⟩) q
    have t := not_lt.mp v
    have c := (p₀.prior.done.all _).trans_lt h
    exact p₀.advance.test.stays m t (c.trans_le t).ne (by rw [p₀.mark]; exact d.symm)
      p₀.prior.done
  have w := p₀.ext.merge _ _ (p₀.prior.done.2.fixed _ p₀.hub)
  rw [w]
  exact fun t => b.enter q (.inr t)

def odd (X : Finset ℕ) (y z : Sheet F) (i j : ℕ) :=
  decide (fund X z i (y.ink j) < fund X y i (y.ink j))

theorem Event.plain (h : i < ceiling X) (q : !odd X y z i j) :
    Clear y z j (y.link i) := by
  apply p₀.clear h
  simpa [odd] using q

theorem Event.charge (h : i < ceiling X) (β : Bool) :
    fund X z i β + (odd X y z i j && decide (y.ink j = β)).toNat ≤ fund X y i β := by
  have t := (p₀.flow h).le β
  by_cases v : odd X y z i j = true ∧ y.ink j = β
  · obtain ⟨u,rfl⟩ := v
    simp [u]
    simpa [odd] using u
  have a : (odd X y z i j && decide (y.ink j = β)) = false := by simpa using v
  simpa [a] using t

theorem Event.same_fund (a : k ∈ x.named) (n : x.link i = x.link k) (β : Bool) :
    fund X y i β = fund X y k β ∧ fund X z i β = fund X z k β := by
  have u := p₀.prior.ext.merge _ _ n
  have t := p₀.ext.merge _ _ u
  simp [fund,u,t]

theorem Event.charge_fixed (h : i < ceiling X) (a : k ∈ x.named) (n : x.link i = x.link k)
    (β : Bool) :
    fund X z k β + (odd X y z i j && decide (y.ink j = β)).toNat ≤ fund X y k β := by
  obtain ⟨v,w⟩ := p₀.same_fund a n β
  rw [← v,← w]
  exact p₀.charge h β

end Sheet
end Symbol
end NR15.Root.Flag
