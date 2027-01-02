import NR15.Root.Tour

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

set_option maxHeartbeats 2800000 in
theorem Itinerary.run (a : Itinerary X D σ τ x J₁ J₂)
    (g : Good X x) (p : Active n X D σ h x α a₀'.1 c)
    (m : Shown D x mask) (u : x.free + x.lead.card ≤ n)
    (b : Named x D (J₁ ++ J₂)) (e : Presents order 0 (J₁ ++ J₂)) :
    ∃ β s d l y L z M c', Includes α β ∧
      (tour F).Runs (depart n mask order J₁.length J₂.length τ a₀') s l ∧
      Active n X D τ h z β s.1 d ∧ More a₀'.1.2.2 s.1.2.2 (L++M) ∧
      l + allowance h σ y c' + allowance h τ z d ≤
        3 + n + allowance h σ x c + 2*rate h σ*J₁.length +
        allowance h τ y c' + 2*rate h τ*J₂.length ∧
      Course X D x J₁ y L ∧ Course X D y J₂ z M ∧
      Series X D s.2 0 a₀'.1.2.2.1 x (J₁++J₂) z (L++M) := by
  obtain ⟨e₁,e₂⟩ := presents_append.mp e
  obtain ⟨β,s,d,l,y,L,t,r,w,q,v,_,z⟩ :=
    wave g p m a.wide u e₁ (fun i h => b _ (List.mem_append_left _ h))
  have y₀ := z.course
  have v' := a.reduced.after g y₀.script.grow
  obtain ⟨p',r'⟩ := w.focus (a₀':=s) a.crop v' y₀.done
  have h' : Named y D J₂ := by
    have c := union_subset_union y₀.ext.sub (Subset.refl D)
    exact fun i h => (b i (List.mem_append_right _ h)).imp (fun e => c e) (fun e => c e)
  have d' : y.free + y.lead.card ≤ n := by
    have := y₀.script.trace.cost.2.1
    omega
  obtain ⟨γ,s',d₁,l',w₁,M,t₁,r₁,w₂,q₁,v₁,t₃,z₁⟩ :=
    wave (a₀':=cropArchive (s,τ)) y₀.done p' (m.after y₀.script.grow)
      (a.narrow.later y₀ a.before) d' e₂ h'
  refine ⟨_,_,_,_,_,_,_,_,d,t.trans t₁,tour_valid r r' r₁,w₂,q.append q₁,?_,y₀,z₁.course,?_⟩
  · omega
  refine z.append ?_ ?_
  · rw [zero_add,←q.length]
    exact z₁
  rw [zero_add]
  exact t₃

end NR15.Root.Index
