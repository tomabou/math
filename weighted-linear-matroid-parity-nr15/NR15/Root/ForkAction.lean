import NR15.Root.PayAction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.direct (r : Room N X D x.live x.link h α f c) (e : X ⊆ N)
    (m : DNS.Book.Good mark S) (u₀ : Plot F) (s : Loud X x.cols (hi X x i j)
      (lo x j) k x.live Z L) :
    Accept X D x r₀ i j σ h N Z L f c α k P Q S mark u₀ := by
  obtain ⟨β,k',y,l,g,n,d,a,v,w,r',t,r₁,h₁⟩ := p₀.begin r e m u₀
  have eq := (t.straight_rule s).1
  subst k'
  obtain ⟨P₁,P₂,p,q,s₀⟩ := s.log
  obtain ⟨a₁,e₁,u⟩ := t.directPlay r₁ s p q
  obtain ⟨g',u₁,m',b,z,o,p',h₂⟩ := t.sweep e r' e₁ u s₀ u₀
  exact ⟨β,g',b,u₁,n+m',y,l,a,a₁.1,v,w.finish z,p',t,r₁,o,by unfold receipt; nlinarith⟩

theorem Fit.loan (r : Room N X D x.live x.link h α f c) (e : X ⊆ N)
    (m : DNS.Book.Good mark S) (u₀ : Plot F) (s : Loud X x.cols (lo x j)
      (residue X x i j ρ) k x.live Z L) :
    Accept X D x r₀ i j σ h N Z L f c α k P Q S mark u₀ := by
  obtain ⟨β,k',y,l,g,n,d,a,v,w,r',t,r₁,h₁⟩ := p₀.begin r e m u₀
  have eq := (t.loan s).1
  subst k'
  obtain ⟨P₁,P₂,p,q,s₀⟩ := s.log
  obtain ⟨a₁,e₁,u⟩ := t.loanPlay r₁ s p q
  obtain ⟨g',u₁,m',b,z,o,p',h₂⟩ := t.sweep e r' e₁ u s₀ u₀
  exact ⟨β,g',b,u₁,n+m',y,l,a,a₁.1,v,w.finish z,p',t,r₁,o,by unfold receipt; nlinarith⟩

end NR15.Root.Index
