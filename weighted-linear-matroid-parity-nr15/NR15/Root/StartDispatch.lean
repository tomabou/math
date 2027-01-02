import NR15.Root.Debits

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

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

def outAction (r : Stock F) (u : Plot F) (x : Sheet F) (i j k : ℕ) (d : ToneData F)
    (f : Vault) (w a : DNS.Book) (s : Stack) : State F :=
  if quietMode d then
    (absorbAt r f (record u (x.link i,x.link j,subtractor d) w) (x.link i) (x.link j),s)
  else if straight d then redir r f u (x.link i) (x.link j) k a s
  else borrow r f u (x.link i) (x.link j) k a s d.1.2 d.2 (subtractor d)

theorem Active.dispatch (p : Active n X D σ h x α c₀ c)
    (g : Appeal X x i j P Q) (o : Orders i j a₁ a₂) (s : ValidStack stack)
    (u : (action F).Runs (startAction c₀.1 c₀.2.1 x i j mark c₀.2.2)
      ((proto X x i j k y l,book₀),(f,u₁),book₁) m) :
    Travel F (launch c₀ stack a₁ a₂ mark)
      (outAction c₀.1 u₁ x i j k (proto X x i j k y l) f book₁ book₀ stack)
      (m+rate h σ) 1 :=
  dispatch_open s (p.sort g o mark) (by rw [p.stock.height]; exact (lead_fee h 0 σ).trans (Nat.le_add_left ..))
    ((action F).mono u (Nat.le_add_right ..))

theorem debit_leaf (g : Appeal X x i j P Q)
    (s : Silent X x.cols (lo x j) (residue X x i j ρ) (x.tag i j ρ) x.live Z L)
    (u : m + charge h b₁ ≤ receipt h σ L x i ρ + charge h c) :
    Debits h σ x (mergeAt x i j Z) (raises (Q ∪ P) L) c b₁ (m+rate h σ) 1 := by
  have v : (mergeAt x i j Z).lead.card + 1 = x.lead.card :=
    lead_card (x:=x.shrink Z) g.leader₁ g.leader₂ g.order
  refine ⟨by omega,?_⟩
  have w : fees (mergeAt x i j Z) = fees x := rfl
  have a : (mergeAt x i j Z).lights L = points (x.ink (x.link i)) ρ := by
    obtain ⟨_,_,_,p,rfl⟩ := s.log
    rw [lights_append,sweep_lights p,lights_single,zero_add]
    rfl
  rw [w,lights_raise,a,length_raise,← v]
  unfold receipt at u
  linarith

theorem sleep_leaf (g : Appeal X x i j P Q)
    (s : Silent X x.cols (lo x j) (residue X x i j ρ) (x.tag i j ρ) x.live Z L) :
    Sleep X D σ h n x i j (mergeAt x i j Z) (raises (Q ∪ P) L) := by
  intro α r c p q o _ stack mark S a b l w u
  obtain ⟨β,f,b',u₁,m,k,y,t,a₀,a₁,e,v,r',j₀,z,t'⟩ :=
    (p.fit g q o).single p.room p.rows u r.2.2 s
  obtain ⟨_,_,_,e',_⟩ := s.log
  have a' := (p.shrink e e'.sub r' (record u₁ (x.tag i j ρ) a₁)).absorb
    (i:=x.link i) (j:=x.link j) (g.good.shrink e'.sub) g.leader₁ g.leader₂ g.order
  refine ⟨β,_,_,_,_,e,?_,a',?_,debit_leaf g s t'⟩
  · have T := p.dispatch g l w v
    have a := j₀.silent s
    have b : subtractor (proto X x i j k y t) = ρ := a.2.symm
    rw [outAction,ite_eq_left ((j₀.quiet_iff a).mpr s.zero),b] at T
    exact T
  rw [raises_merge]; exact z

end NR15.Root.Index
