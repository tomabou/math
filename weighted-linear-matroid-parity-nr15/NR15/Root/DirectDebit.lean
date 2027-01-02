import NR15.Root.StartDispatch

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

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

theorem fork_more (a : More u₀ u₁ (raises (Q ∪ P ∪ S) L))
    (b : More u₁ u₂ (raises (insert k (Q ∪ P ∪ S)) M₀))
    (d : More u₂ u₃ (raises (Q ∪ P ∪ S) H₀)) :
    More u₀ u₃ (raises S (raises (Q ∪ P) (forkLog k L M₀ H₀))) := by
  rw [raises_merge,forkLog,raises_append,raises_append,raises_merge,singleton_union]
  exact a.append (b.append d)

theorem direct_debit
    (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
    (c₁ : Call X (x.shrink Z) k (x.link j) k x₁ M₀)
    (c₂ : Call X x₁ (x.link i) (x.link j) k x₂ H₀)
    (u : m + charge h b₁ ≤ receipt h σ L x i 0 + charge h c)
    (v : Debits h σ (x.shrink Z) x₁ M₀ b₁ b₂ m₁ d₁)
    (w : Debits h σ x₁ x₂ H₀ b₂ b₃ m₂ d₂) :
    Debits h σ x x₂ (raises (Q ∪ P) (forkLog k L M₀ H₀)) c b₃
      (m+rate h σ+(m₁+m₂)) (1+(d₁+d₂)) := by
  obtain ⟨_,_,_,_,p⟩ := s.log
  obtain ⟨e,t⟩ := v
  have l : (x.shrink Z).lead = x.lead := rfl
  have f : fees (x.shrink Z) = fees x := rfl
  rw [l] at e
  rw [l,f] at t
  refine ⟨by have := w.turns; omega,?_⟩
  rw [length_raise,fork_length,lights_raise,fork_lights,c₂.ext.lights c₁.declared,
    sweep_lights p]
  simp only [receipt,points,ite_true,mul_zero] at u
  linarith [w.pay]

theorem ready_fixed (p : Extends x x₁) (m : i ∈ x.named)
    (f : Hot X D σ (x.cols i)) (g : x₁.link i = i) : Ready X D σ x₁ i := by
  rw [Ready,g,p.values _ m]
  exact ⟨f,f⟩

theorem ready_next (s : Stocked X D σ h α x₁ r₀) (p : Extends x x₁)
    (m : i ∈ x.named) (f : Hot X D σ (x.cols i)) (g : Good X x₁)
    (v : x₁.link i ≤ k) (d : k < width σ) : Ready X D σ x₁ i := by
  rw [Ready,p.values _ m]
  exact ⟨f,s.first _ (g.2.mem _ (p.sub m)) (v.trans_lt d)⟩

end NR15.Root.Index
