import NR15.Root.DirectDebit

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

set_option maxHeartbeats 2500000 in
theorem sleep_direct (g : Appeal X x i j P Q)
    (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
    (t₁ : Call X (x.shrink Z) k (x.link j) k x₁ M₀)
    (r₁ : Sleep X D σ h n (x.shrink Z) k (x.link j) x₁ M₀)
    (t₂ : Call X x₁ (x.link i) (x.link j) k x₂ H₀)
    (r₂ : Sleep X D σ h n x₁ (x.link i) (x.link j) x₂ H₀) :
    Sleep X D σ h n x i j x₂ (raises (Q ∪ P) (forkLog k L M₀ H₀)) := by
  intro α r c p q o last stack mark S a b l w u
  obtain ⟨β,f,b',u₁,m,y,t,a₀,a₁,e,v,r',j₀,d,z,t'⟩ :=
    (p.fit g q o).direct p.room p.rows u r.2.2 s
  obtain ⟨_,_,_,_,e'⟩ := s.log
  have a' := p.shrink e e'.sub r' u₁
  have h₀ := s.aim.touched s.present
  have h₁ : k < width σ := q.2 false k h₀ (by
    intro a
    apply s.aim.top.2.1
    simp [hi,trim,DP.skip,a])
  have v₁ := p.stock.interior (p.stock.start h₀) h₁ g.good
  have v₂ : Ready X D σ x (x.link j) := by
    rw [Ready,g.rightmost.fixed]
    exact ⟨o.2,o.2⟩
  have T := p.dispatch g l w v
  obtain ⟨h₂,h₃,h₄⟩ := j₀.still (j₀.straight_rule s).2
  rw [outAction,h₃,if_neg (by decide),h₂,if_pos rfl] at T
  rw [h₄] at t'
  obtain ⟨γ,r'',b'',m₁,d₁,e₁,w₁,p₁,q₁,u'⟩ :=
    r₁ a' v₁ v₂ (t₂.ext.later.trans last) (a:=k) (b:=x.link j) (.inl ⟨rfl,rfl⟩)
      (w.push (startCmd (x.link i) (x.link j) a₀)) (put_ok d k)
  obtain ⟨g',f',v',_⟩ := g.straight_next s t₁
  have ext := (shrink_ext e'.sub).trans t₁.ext
  obtain ⟨δ,r''',b''',m₂,d₂,e₂,w₂,p₂,q₂,u''⟩ :=
    r₂ p₁ (ready_fixed ext g.late q.2 f') (ready_next p₁.stock ext g.early o.2 g' v' h₁)
      last (a:=x.link i) (b:=x.link j) (.inl ⟨rfl,rfl⟩) w d
  exact ⟨_,_,_,_,_,e.trans (e₁.trans e₂),T.append (w₁.append w₂),p₂,
    fork_more z q₁ q₂,direct_debit s t₁ t₂ t' u' u''⟩

end NR15.Root.Index
