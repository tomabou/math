import NR15.Root.ShiftDebit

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

theorem Active.close (p : Active n X D σ h x α c₀ c)
    (l : j ∈ x.named) (s : ValidStack stack) :
    Travel F (c₀,push stack (endCmd i j)) (absorbAt c₀.1 c₀.2.1 c₀.2.2 i (x.link j),stack)
      (rate h σ) 1 := by
  refine Job.Path.single (by simp [busy,push]) (Job.branch_true ?_ ?_)
  · simp [closing,endCmd]
  refine ⟨?_,?_⟩
  · simp [closeNode,pop_push s,endCmd,p.ask l]
  change height c₀.1 + 1 ≤ _
  rw [p.stock.height]
  exact lead_fee _ 0 _

variable (g₀ : Appeal X x i j P Q) (s : Loud X x.cols (lo x j) (residue X x i j ρ) k x.live Z L)
  (t₁ : Call X (x.loan i j k ρ Z) k x.free k x₁ M₀)
  (t₂ : Call X x₁ (x.link j) x.free k x₂ H₀)
include g₀ s

include t₁ t₂ in
set_option maxHeartbeats 2500000 in
theorem sleep_shift
    (r₁ : Sleep X D σ h n (x.loan i j k ρ Z) k x.free x₁ M₀)
    (r₂ : Sleep X D σ h n x₁ (x.link j) x.free x₂ H₀) :
    Sleep X D σ h n x i j (x₂.join (x.link i) (x₂.link (x.link j)))
      (raises (Q ∪ P) (forkLog k L M₀ H₀)) := by
  intro α r c p q o last stack mark S a b l w u
  change x₂.free ≤ n at last
  obtain ⟨β,f,b',u₁,m,y,t,a₀,a₁,e,v,r',j₀,d,z,t'⟩ :=
    (p.fit g₀ q o).loan p.room p.rows u r.2.2 s
  obtain ⟨_,_,_,_,e'⟩ := s.log
  have a' := p.shrink e e'.sub r' u₁
  have h₀ := g₀.touch s
  have h₁ : k < width σ := o.2 false k h₀ s.aim.top.2.1
  have nt := t₂.ext.later.trans last
  obtain ⟨u₀,v₂⟩ := ready_shift (c₀:=(r.1,f,u₁)) g₀ s j₀ a' (t₁.ext.later.trans nt)
  have v₁ := u₀.stock.interior (u₀.stock.start h₀) h₁ (g₀.loan_ok s)
  have T := p.dispatch g₀ l w v
  have h₂ := (j₀.loan s).2
  have h₃ : subtractor (proto X x i j k y t) = ρ := h₂.2.symm
  rw [outAction,j₀.nonsilent h₂ s.present,ite_eq_right (by decide),j₀.active h₂,
    ite_eq_right (by decide),h₃] at T
  rw [← h₂.2] at t'
  have w' := w.push (endCmd (x.link i) (x.link j))
  obtain ⟨γ,r'',b'',m₁,d₁,e₁,w₁,p₁,q₁,u'⟩ :=
    r₁ u₀ v₁ v₂ nt (a:=k) (b:=x.free) (.inl ⟨rfl,rfl⟩)
      (w'.push (startCmd (x.link j) x.free a₀)) (put_ok d k)
  obtain ⟨g',f',v',_⟩ := g₀.loan_next s t₁
  have ext := (g₀.loan_ext s).trans t₁.ext
  have ff : x.free ∈ (x.loan i j k ρ Z).named := mem_insert_self ..
  obtain ⟨δ,r''',b''',m₂,d₂,e₂,w₂,p₂,q₂,u''⟩ :=
    r₂ p₁ (ready_fixed ext g₀.early o.2 f') (ready_next p₁.stock t₁.ext ff v₂.1 g' v' h₁)
      last (a:=x.link j) (b:=x.free) (.inl ⟨rfl,rfl⟩) w' d
  obtain ⟨g'',_,c',a',b'⟩ := g₀.loan_pair s t₁ t₂
  have w₃ := p₂.close (i:=x.link i) (t₂.ext.sub (ext.sub g₀.early)) w
  rw [borrow,p.stock.free] at T
  exact ⟨_,_,_,_,_,e.trans (e₁.trans e₂),T.append (w₁.append (w₂.append w₃)),
    p₂.absorb g'' a' b' c',fork_more z q₁ q₂,shift_debit g₀ s t₁ t₂ t' u' u''⟩

omit g₀ s in
theorem sleep (X D : Finset ℕ) (σ : Schema) (h n : ℕ) :
    Induction X (Sleep (F:=F) X D σ h n) where
  swap := sleep_flip
  leaf := sleep_leaf
  straight := sleep_direct
  shift := fun g s t₁ r₁ t₂ => sleep_shift g s t₁ t₂ r₁

end NR15.Root.Index
