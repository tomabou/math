import NR15.Root.Archive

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

set_option maxHeartbeats 2500000 in
theorem Roster.run (z : Roster X D σ h n x J x₁ L)
    (p : Active n X D σ h x α a₀'.1 c) (m : Shown D x mask)
    (a : Docket X D σ x J) (u : x₁.free ≤ n) (e : Presents order k J)
    (prev : Job.Trace (round F) ((n,mask),order) a₁' k a₀' m₁) :
    ∃ β s d l, Includes α β ∧
      Job.Trace (round F) ((n,mask),order) a₁' (k+J.length) s l ∧
      Active n X D σ h x₁ β s.1 d ∧ More a₀'.1.2.2 s.1.2.2 L ∧
      l + allowance h σ x₁ d ≤ m₁ + allowance h σ x c + 2 * rate h σ * J.length ∧
      (∀ r < k, s.2 r = a₀'.2 r) ∧ Series X D s.2 k a₀'.1.2.2.1 x J x₁ L := by
  induction z generalizing α a₀' c k m₁ with
  | nil g b =>
    exact ⟨_,_,_,_,.refl _,prev,p,More.nil _,by simp,fun _ _ => rfl,.nil g b⟩
  | @step x y z i j J L M g b t v ih =>
    obtain ⟨o,n⟩ := e.take
    obtain ⟨a₁,a₂⟩ := a _ List.mem_cons_self
    obtain ⟨β,s,d,l,r,w,p',x',y',o',z'⟩ :=
      round_ok g p m t a₁ a₂ (v.course.ext.later.trans u) o
    have f := (t.test.growth b).1
    have g' : Docket X D σ y J := by
      intro j q
      obtain ⟨l,h⟩ := a j (.tail _ q)
      exact ⟨l.after g f t.test.lead,h.after g f t.test.lead⟩
    obtain ⟨γ,s',d',l',r',w',p'',h₁,h₂,h₃,h₄⟩ :=
      ih p' (m.after f) g' u n (prev.push w)
    rw [List.length_cons,show k+(J.length+1)=k+1+J.length by omega]
    refine ⟨_,_,_,_,r.trans r',w',p'',x'.append h₁,?_,fun i v =>
      (h₃ i (by omega)).trans (o' i v),.step g b t.toCharged ?_ ?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [h₃ k (by omega)]; exact z'
    rw [x'.length,length_raise] at h₄
    exact h₄

theorem Roster.cap (z : Roster X D σ h n x J x₁ L)
    (u : x.free + x.lead.card ≤ n) : x₁.free ≤ n := by
  have := z.course.script.trace.cost.2.1
  omega

theorem patrol (g : Good X x) (p : Active n X D σ h x α a₀'.1 c) (m : Shown D x mask)
    (a : Docket X D σ x J) (u : x.free + x.lead.card ≤ n) (e : Presents order 0 J)
    (b : Named x D J) :
    ∃ β s d l y L, Includes α β ∧
      (Job.cycle (round F)).Runs ((((n,mask),order),J.length),a₀') s l ∧
      Active n X D σ h y β s.1 d ∧ More a₀'.1.2.2 s.1.2.2 L ∧
      l + allowance h σ y d ≤ 1 + allowance h σ x c + 2 * rate h σ * J.length ∧
      Series X D s.2 0 a₀'.1.2.2.1 x J y L := by
  obtain ⟨_,_,z⟩ := roster (σ:=σ) (h:=h) (n:=n) g b p.below
  obtain ⟨_,s,d,l,o,r,t,q,c',_,w⟩ := z.run p m a (z.cap u) e .nil
  rw [zero_add] at r
  exact ⟨_,_,_,_,_,_,o,r.run,t,q,c',w⟩

end NR15.Root.Index
