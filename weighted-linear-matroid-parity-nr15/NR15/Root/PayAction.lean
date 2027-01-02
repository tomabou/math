import NR15.Root.NodeAction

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

def receipt (h : ℕ) (σ : Schema) (L : Log F) (x : Sheet F) (i : ℕ) (ρ : F) :=
  8 * rate h σ + 4 * rate h σ * L.length + full h σ * points (x.ink (x.link i)) ρ

abbrev Accept (X D : Finset ℕ) (x : Sheet F) (r : Stock F) (i j : ℕ)
    (σ : Schema) (h : ℕ) (N Z : Finset ℕ) (L : Log F) (f : Vault) (c : ℕ)
    (α : World) (k : ℕ) (P Q S : Finset ℕ) (mark : DNS.Book) (u₀ : Plot F) :=
  ∃ β g b u₁ n y l a w, Includes α β ∧
    (action F).Runs (startAction r f x i j mark u₀) ((proto X x i j k y l,a),(g,u₁),w) n ∧
    Room N X D Z x.link h β g b ∧ Judgment X D σ h β x r i j P Q k y l ∧
    DNS.Book.Good a (Q ∪ P ∪ S) ∧ More u₀ u₁ (raises (Q ∪ P ∪ S) L) ∧
    n + charge h b ≤ receipt h σ L x i (ratio X x i j k) + charge h c

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.single (r : Room N X D x.live x.link h α f c) (e : X ⊆ N)
    (m : DNS.Book.Good mark S) (u₀ : Plot F) (s : Silent X x.cols (lo x j)
      (residue X x i j ρ) (x.tag i j ρ) x.live Z L) :
    ∃ β g b u₁ n k y l a w, Includes α β ∧
      (action F).Runs (startAction r₀ f x i j mark u₀) ((proto X x i j k y l,a),(g,u₁),w) n ∧
      Room N X D Z x.link h β g b ∧ Judgment X D σ h β x r₀ i j P Q k y l ∧
      More u₀ (record u₁ (x.tag i j ρ) w) (raises (Q ∪ P ∪ S) L) ∧
      n + charge h b ≤ receipt h σ L x i ρ + charge h c := by
  obtain ⟨β,k,y,l,g,n,d,mark₁,a,v,w,t,r₁,h₁⟩ := p₀.begin r e m u₀
  obtain ⟨g',u₁,r₂,m',b,z,o,p,h₂⟩ := t.leaf e w r₁ s u₀
  rw [← (t.silent s).2] at h₁
  refine ⟨β,g',b,u₁,n+m',k,y,l,mark₁,r₂,a,?_,p,t,o,?_⟩
  · exact v.finish z
  unfold receipt; nlinarith

end NR15.Root.Index
