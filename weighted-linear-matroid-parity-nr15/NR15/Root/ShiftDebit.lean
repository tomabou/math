import NR15.Root.DirectRun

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

variable (g₀ : Appeal X x i j P Q) (s : Loud X x.cols (lo x j) (residue X x i j ρ) k x.live Z L)
  (t₁ : Call X (x.loan i j k ρ Z) k x.free k x₁ M₀)
  (t₂ : Call X x₁ (x.link j) x.free k x₂ H₀)
include g₀ s

theorem ready_shift (j₀ : Judgment X D σ h α x c₀.1 i j P Q k y l)
    (p : Active n X D σ h (x.shrink Z) α c₀ c) (n' : (x.loan i j k ρ Z).free ≤ n) :
    Active n X D σ h (x.loan i j k ρ Z) α
      (add c₀.1 (truncate y k) l (x.tag i j ρ),c₀.2) c ∧
      Ready X D σ (x.loan i j k ρ Z) x.free := by
  have u := (j₀.loan s).2
  have l' := j₀.line u
  have a := j₀.start.loan_image l' j₀.peak u.1 (j₀.equation u)
    (j₀.start.frame.void (δ:=false) (g₀.touch s))
  have b : Parent X (x.clip i j k ρ) l :=
    (j₀.head u).eqOn fun _ t => g₀.clipped s (mem_insert_of_mem t)
  have eq : ink (truncate y k) = x.ink (x.link i) := l'.ink.trans (p.stock.color _ g₀.late)
  obtain ⟨_,_,_,_,w⟩ := s.log
  have d := g₀.loan_ok s
  refine ⟨⟨p.stock.draft (g₀.good.shrink w.sub) p.frame (t:=x.tag i j ρ) g₀.late
    a b eq,p.frame,p.room,p.below,p.disj,fun _ m =>
      mem_range.mpr ((d.1.early _ m).trans_le n')⟩,?_⟩
  have e : (x.loan i j k ρ Z).link x.free = x.free := g₀.good.1.untouched _ g₀.good.1.new
  have e' : (x.loan i j k ρ Z).cols x.free = x.clip i j k ρ := by simp [loan,draft,shrink]
  rw [Ready,e,e']
  exact ⟨a.hot p.frame,a.hot p.frame⟩

include t₁ t₂ in
theorem shift_debit (u : m + charge h b₁ ≤ receipt h σ L x i ρ + charge h c)
    (v : Debits h σ (x.loan i j k ρ Z) x₁ M₀ b₁ b₂ m₁ d₁)
    (w : Debits h σ x₁ x₂ H₀ b₂ b₃ m₂ d₂) :
    Debits h σ x (x₂.join (x.link i) (x₂.link (x.link j)))
      (raises (Q ∪ P) (forkLog k L M₀ H₀)) c b₃
      (m+rate h σ+(m₁+(m₂+rate h σ))) (1+(d₁+(d₂+1))) := by
  obtain ⟨_,_,_,_,p⟩ := s.log
  obtain ⟨e,t⟩ := v
  obtain ⟨_,_,c',a,b⟩ := g₀.loan_pair s t₁ t₂
  have d := lead_card a b c'
  have l : (x.loan i j k ρ Z).lead.card = x.lead.card+1 :=
    (g₀.good.shrink p.sub).draft_card .. 
  have f : fees (x.loan i j k ρ Z) = fees x + points (x.ink (x.link i)) ρ :=
    fees_draft (g₀.good.shrink p.sub) (x.clip i j k ρ) (x.tag i j ρ)
  rw [l] at e
  rw [l,f] at t
  refine ⟨by have := w.turns; omega,?_⟩
  have f' : fees (x₂.join (x.link i) (x₂.link (x.link j))) = fees x₂ := rfl
  have x' : (x₂.join (x.link i) (x₂.link (x.link j))).lights (forkLog k L M₀ H₀) =
    x₂.lights (forkLog k L M₀ H₀) := rfl
  rw [length_raise,fork_length,lights_raise,x',f',fork_lights,t₂.ext.lights t₁.declared,
    sweep_lights p]
  unfold receipt at u
  have w' := w.pay
  rw [← d] at w'
  linarith

end NR15.Root.Index
