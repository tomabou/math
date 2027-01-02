import NR15.Root.Contest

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

variable {mask : Mem Bool} {v₀ : ℕ}

structure Replied (n : ℕ) (mask : Mem Bool) (X D : Finset ℕ) (σ : Schema) (h : ℕ)
    (x : Sheet F) (i j : ℕ) (x₁ : Sheet F) (L : Log F)
    (α : World) (r : Core F) (c : ℕ) : Prop where
  done : ∃ β s b m, Includes α β ∧ (compete F).Runs (vs n mask i j r) s m ∧
    Active n X D σ h x₁ β s b ∧ More r.2.2 s.2.2 (raises {i} L) ∧
    m + allowance h σ x₁ b ≤ allowance h σ x c + rate h σ

variable (p₀ : Active n X D σ h x α c₀ c) (m₀ : Shown D x mask)
include p₀

theorem Active.idle (u : (compete F).Runs (vs n mask a₁ a₂ c₀) c₀ (rate h σ)) :
    Replied n mask X D σ h x a₁ a₂ x [] α c₀ c :=
  ⟨_,_,_,_,.refl _,u,p₀,More.nil _,le_of_eq (add_comm _ _)⟩

theorem Active.limit (g : Good X x) : x.lead.card ≤ n := by
  have q : x.lead ⊆ range n := fun _ t => p₀.names (g.2.leaders_iff.mp t).1
  simpa using card_le_card q

include m₀
theorem Active.ordinary (q : i ∈ x.named) (o : j ∈ x.named)
    (r : Orders i j a₁ a₂) :
    ordinary (vs n mask a₁ a₂ c₀) = true ∧
      (heated (vs n mask a₁ a₂ c₀) = true ↔ x.link i ≠ x.link j) := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Index.ordinary,vs,heated,m₀.clear _ q,m₀.clear _ o,p₀.ask q,p₀.ask o,ne_comm]

theorem Active.same (q : i ∈ x.named) (o : j ∈ x.named)
    (r : Orders i j a₁ a₂) (e : x.link i = x.link j) :
    Replied n mask X D σ h x a₁ a₂ x [] α c₀ c := by
  obtain ⟨a,b⟩ := p₀.ordinary m₀ q o r
  have t := Bool.eq_false_iff.mpr (mt b.mp (not_not.mpr e))
  apply p₀.idle
  refine Job.branch_true a ⟨(vs n mask a₁ a₂ c₀,false),⟨rfl,t.symm,?_⟩,
    Job.branch_false rfl ⟨_,⟨rfl,rate_pos ..⟩,trivial _ _ (rate_pos ..)⟩⟩
  change height c₀.1+1 ≤ _
  rw [p₀.stock.height]; exact lead_fee _ 0 _

theorem Active.race (q : i ∈ x.named) (o : j ∈ x.named)
    (r : Orders i j a₁ a₂) (e : x.link i ≠ x.link j)
    (g : Good X x) (a : Feed X D x i j x₁ L)
    (w : Ready X D σ x i) (z : Ready X D σ x j) (cap : x₁.free ≤ n)
    (t : Sleep X D σ h n x i j x₁ L) :
    Replied n mask X D σ h x a₁ a₂ x₁ L α c₀ c := by
  obtain ⟨v,b⟩ := p₀.ordinary m₀ q o r
  obtain ⟨β,s,u,m,d,l,y,f,k,j⟩ := t p₀ w z cap r zero_stack (good_mark a₁)
  have ceil : d ≤ 3*n := by have := j.turns; have := p₀.limit g; omega
  refine ⟨β,s,u,m+rate h σ,l,Job.branch_true v
    ⟨(vs n mask a₁ a₂ c₀,true),⟨rfl,(b.mpr e).symm,?_⟩,
    Job.branch_true rfl ⟨_,⟨rfl,?_⟩,(Index.race F).mono (race_ok y ceil) ?_⟩⟩,f,k,?_⟩
  · change height c₀.1+1 ≤ _
    rw [p₀.stock.height]; exact (lead_fee _ 0 _).trans (Nat.le_add_left ..)
  · have := rate_pos h σ; omega
  · have := rate_pos h σ; omega
  have := settled a j
  omega

end NR15.Root.Index
