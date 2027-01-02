import NR15.Root.Lineup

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

def startWave (F : Type) [Field F] [DecidableEq F] : Job.Body F (File × ℕ) (Archive F) :=
  (Job.step (fun z => ((z.1.1.1,z.1.1.2+z.1.2),z.2)) (by circuit)).seq (round F)
set_option maxHeartbeats 2500000 in
theorem Roster.work (z : Roster X D σ h n x J x₁ L)
    (p : Active n X D σ h x α a₀'.1 c) (masked : Shown D x mask)
    (a : Lineup X D σ x J) (u : x₁.free ≤ n) (e : Presents order k J)
    (prev : Job.Trace (startWave F) (((n,mask),order),m₂) a₁' m a₀' m₁)
    (eq : k = m₂+m) :
    ∃ β s d l, Includes α β ∧
      Job.Trace (startWave F) (((n,mask),order),m₂) a₁' (m+J.length) s l ∧
      Active n X D σ h x₁ β s.1 d ∧ More a₀'.1.2.2 s.1.2.2 L ∧
      l + allowance h σ x₁ d ≤ m₁ + allowance h σ x c + 2 * rate h σ * J.length ∧
      (∀ r < k, s.2 r = a₀'.2 r) ∧ Series X D s.2 k a₀'.1.2.2.1 x J x₁ L := by
  induction z generalizing α a₀' c k m₁ m with
  | nil g b =>
    exact ⟨_,_,_,_,.refl _,prev,p,More.nil _,by simp,fun _ _ => rfl,.nil g b⟩
  | @step x y z i j J L M g b t v ih =>
    obtain ⟨o,ord⟩ := e.take
    obtain ⟨a₁,a₂⟩ := a _ List.mem_cons_self
    obtain ⟨β,s,d,l,r,w,p',x',y',o',z'⟩ :=
      round_active g p masked t (a₁.2.warm g p.stock) (a₂.warm g p.stock) (v.course.ext.later.trans u) o
    have f := (t.test.growth b).1
    have g' := a.after g b t.test
    have q : (startWave F).Runs (((((n,mask),order),m₂),m),a₀') s l := by
      subst k
      exact ⟨_,⟨rfl,(round F).pos w⟩,w⟩
    obtain ⟨γ,s',d',l',r',w',p'',h₁,h₂,h₃,h₄⟩ :=
      ih p' (masked.after f) g' u ord (prev.push q) (by omega)
    rw [List.length_cons,show m+(J.length+1)=m+1+J.length by omega]
    refine ⟨_,_,_,_,r.trans r',w',p'',x'.append h₁,?_,fun i v =>
      (h₃ i (by omega)).trans (o' i v),.step g b t.toCharged ?_ ?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [h₃ k (by omega)]; exact z'
    rw [x'.length,length_raise] at h₄
    exact h₄


end NR15.Root.Index
