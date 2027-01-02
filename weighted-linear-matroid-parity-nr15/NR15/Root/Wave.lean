import NR15.Root.Launch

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

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

variable {τ : Schema}

theorem wave (g : Good X x) (p : Active n X D σ h x α a₀'.1 c)
    (m : Shown D x mask) (a : Lineup X D σ x J)
    (u : x.free + x.lead.card ≤ n) (e : Presents order k J)
    (b : Named x D J) :
    ∃ β s d l y L, Includes α β ∧
      (Job.cycle (startWave F)).Runs (((((n,mask),order),k),J.length),a₀') s l ∧
      Active n X D σ h y β s.1 d ∧ More a₀'.1.2.2 s.1.2.2 L ∧
      l + allowance h σ y d ≤ 1 + allowance h σ x c + 2 * rate h σ * J.length ∧
      (∀ r < k, s.2 r = a₀'.2 r) ∧ Series X D s.2 k a₀'.1.2.2.1 x J y L := by
  obtain ⟨_,_,z⟩ := roster (σ:=σ) (h:=h) (n:=n) g b p.below
  obtain ⟨_,s,d,l,o,r,t,q,c',w,v⟩ := z.work p m a (z.cap u) e (m₂:=k) .nil rfl
  rw [zero_add] at r
  exact ⟨_,_,_,_,_,_,o,r.run,t,q,c',w,v⟩

theorem early_lead (r : Course X D x J x₁ L) (a : i ∈ x.lead) (w : ceiling X ≤ i)
    (p : ∀ u ∈ J, u.1 < i ∧ u.2 < i) : i ∈ x₁.lead := by
  induction r with
  | endAt => exact a
  | step g b v y ih =>
    obtain ⟨l,r⟩ := p _ List.mem_cons_self
    exact ih (v.test.stays a w ((g.all _).trans_lt l).ne ((g.all _).trans_lt r).ne g)
      (fun _ m => p _ (.tail _ m))

end NR15.Root.Index
