import NR15.Root.Execute

/-! The local interface for a compiled comparison: the released
column budget pays for its execution plus all future work on the
discrepancies it returns. The persistent balance is shared across
trials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Engine
open NR53 NR15.Run NR15.Run.Forest Finset World
variable {F I H X : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m n b c : ℕ} {r : Mem ℕ}
  {w : World} {g : Report} {p q : Option I} {f : Mem ℕ}
  {P : Probe X} {A : X → ℕ → Prop} {x y : X}

def time (n c : ℕ) : ℝ := ↑(ticks n * c)

theorem time_pos (n : ℕ) (m : 0 < c) : 1 ≤ time n c := by
  unfold time ticks
  exact_mod_cast Nat.mul_pos (Nat.succ_pos _) m

theorem time_mono (n : ℕ) (h : c ≤ b) : time n c ≤ time n b :=
  Nat.cast_le.mpr (Nat.mul_le_mul_left _ h)

theorem time_ge (n : ℕ) (h : c ≤ b) : (c:ℝ) ≤ time n b :=
  Nat.cast_le.mpr (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

def QueryOf (P : Probe X) (t : Trial K L) (e : I → ℕ) (n : ℕ)
    (A : X → ℕ → Prop) (x : X) (b : ℕ) (p q : Option I) (allowance : ℕ) :=
  ∃ y z c g, A y z ∧ P (x,code e p,code e q) (y,g) (time n (1+c)) ∧
    Report.Valid t e p q g ∧ z + c + g.2.1 + g.2.1 * ticks n ≤ b + allowance

def Supplies (P : Probe X) (t : Trial K L) (e : I → ℕ) (n : ℕ)
    (f : Mem ℕ) (A : X → ℕ → Prop) :=
  ∀ x b, A x b → ∀ p q : Option I,
    (∀ i, p = some i → t.mark i) → (∀ j, q = some j → t.mark j) →
    QueryOf P t e n A x b p q (f (if code e p = 0 then 0 else code e q))

theorem Supplies.serve (s : Supplies P t e n f A) (v : Sound t a e w r)
    (h : A x b) (d : goal w ≠ 0) (z : (cell w).1 = true)
    (cap : (names e).card ≤ n) :
    ∃ y c g u, A y u ∧ bend P ((n,x),w)
        ((n,y),w.splice w.order.1 w.order.2 g) (time n c) ∧ 0 < c ∧
      let r' := redirect r w.order.2 w.order.1
      let w' := w.splice w.order.1 w.order.2 g
      Sound t a e w' r' ∧
      reserve n f e r' w' + u + c ≤ reserve n f e r w + b := by
  obtain ⟨⟨p,u⟩,⟨q,j⟩⟩ := v.1.ready d
  obtain ⟨_,m,_⟩ := u.2
  obtain ⟨_,l,_⟩ := j.2
  obtain ⟨y,c,w₀,g,k,f₁,q₁,p₁⟩ := s _ _ h p q (fun i b => (m.lead _ b).2)
    (fun i b => (l.lead _ b).2)
  obtain ⟨a₁,d₁⟩ := v.splice d z (cases_order w).1 (cases_order w).2 u j q₁ cap f
  let cost := 1 + w₀ + g.2.1 + (loser w).2.2.1
  have y₁ : 0 < cost := by unfold cost; omega
  refine ⟨y,cost,g,c,k,?_,y₁,a₁,?_⟩
  · have t₀ : ask ((n,x),w) = (x,code e p,code e q) := by
      simp only [ask,u.1,j.1]
    refine ⟨time_pos n y₁,(y,g),_,t₀.symm ▸ f₁,time_mono n ?_,
      time_ge n ?_,time_ge n ?_,rfl⟩ <;> dsimp only [cost] <;> omega
  have f₂ : lost (w.1.2 w.order.1) (w.1.2 w.order.2) =
      if code e p = 0 then 0 else code e q := by
    change lost (focus w) (loser w) = _
    rw [lost,u.1,j.1]
  rw [f₂] at d₁
  unfold cost loser
  omega

end NR15.Root.DNS.Engine
