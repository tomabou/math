import NR15.Tier.WwOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR15.Canopy
open scoped Classical
variable {n m s t k l i j a b c d r : ℕ} {e : Fin m ↪ Fin n}
  {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {R : ℕ → ℕ → Prop} {g h : Fin m}
set_option maxHeartbeats 900000

theorem weave {A B : ℕ → Prop} {I : ℕ → ℕ → Prop}
    (zero : I 0 0)
    (left : ∀ a < k, ∀ b ≤ l, ¬A a → I a b → I (a+1) b)
    (right : ∀ a ≤ k, ∀ b < l, ¬B b → I a b → I a (b+1))
    (merge : ∀ a < k, ∀ b < l, R a b → A a → B b → I a b → I (a+1) (b+1))
    (ord : ∀ a b c d, a < c → R a b → R c d → B b → B d → b < d)
    (p : ∀ a < k, A a → ∃ b < l, R a b ∧ B b)
    (q : ∀ b < l, B b → ∃ a < k, R a b ∧ A a)
    (inject : ∀ a b d, R a b → R a d → B b → B d → b = d) :
    I k l := by
  suffices z : ∀ r, ∀ i ≤ k, ∀ j ≤ l, i+j = r →
      (∀ a < i, A a → ∃ b < j, R a b ∧ B b) →
      (∀ b < j, B b → ∃ a < i, R a b ∧ A a) → I i j from z (k+l) k le_rfl l le_rfl rfl p q
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro i k₀ j l₀ r₀ p q
    by_cases v : ∃ a, i = a+1 ∧ ¬A a
    · obtain ⟨a,rfl,h⟩ := v
      refine left a k₀ j l₀ h (ih (a+j) (by omega) a (by omega) j l₀ rfl
        (fun t g => p t (by omega)) ?_)
      intro b c d
      obtain ⟨t,e,f,u⟩ := q b c d
      have : t ≠ a := by rintro rfl; contradiction
      exact ⟨t,by omega,f,u⟩
    by_cases w : ∃ b, j = b+1 ∧ ¬B b
    · obtain ⟨b,rfl,h⟩ := w
      refine right i k₀ b l₀ h (ih (i+b) (by omega) i k₀ b (by omega) rfl ?_
        (fun t g => q t (by omega)))
      intro a c d
      obtain ⟨t,e,f,u⟩ := p a c d
      have : t ≠ b := by rintro rfl; contradiction
      exact ⟨t,by omega,f,u⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact zero
      | succ b =>
        have d : B b := by_contra fun h => w ⟨b,rfl,h⟩
        obtain ⟨_,e,_⟩ := q b (Nat.lt_succ_self _) d
        omega
    | succ a =>
      have d : A a := by_contra fun h => v ⟨a,rfl,h⟩
      obtain ⟨u,h,s,t⟩ := p a (Nat.lt_succ_self _) d
      cases j with
      | zero => omega
      | succ b =>
        have e : B b := by_contra fun h => w ⟨b,rfl,h⟩
        obtain ⟨c,f,g,y⟩ := q b (Nat.lt_succ_self _) e
        have l : a = c := by
          by_contra h₁
          have := ord c b a u (by omega) g s e t
          omega
        subst c
        refine merge a k₀ b l₀ g d e (ih (a+b) (by omega) a (by omega) b (by omega) rfl ?_ ?_)
        · intro r h w
          obtain ⟨i,_,j,z⟩ := p r (by omega) w
          exact ⟨i,ord _ _ _ _ h j g z e,j,z⟩
        intro r h w
        obtain ⟨i,b₀,j,z⟩ := q r (by omega) w
        have k : i ≠ a := by
          rintro rfl
          exact h.ne (inject _ _ _ j g w e)
        exact ⟨i,by omega,j,z⟩

end NR15.Vote
