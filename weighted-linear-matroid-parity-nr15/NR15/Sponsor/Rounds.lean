import NR15.Sponsor.Game

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}

abbrev Tour := ℕ × Wallet
def step (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (a : Mem Bool) (h : ℕ)
    (g : Mem ℕ) (r : Tour) : Tour :=
  if live r.2 then (r.1,move w e t a h r.1 r.2)
  else (r.1+1,r.2.1,r.2.2.1,g (r.1+1))

inductive March (n : ℕ) (step : Tour → Tour) : Tour → Tour → ℕ → Prop
  | nil (s : Tour) : March n step s s 0
  | cons {s f : Tour} {k : ℕ} (v : s.1 < n) (a : March n step (step s) f k) :
      March n step s f (k+1)

theorem March.trans {f : Tour → Tour} {x y z : Tour}
    (u : March n f x y k) (v : March n f y z l) : March n f x z (k+l) := by
  induction u with
  | nil => simpa using v
  | cons a _ ih => simpa only [add_assoc,add_comm,add_left_comm] using cons a (ih v)

structure Donated (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (n h t : ℕ)
    (p q : Mem ℕ) (b c : Pin) (k i m : ℕ) : Prop where
  fit : Fit S H w e n h t q c
  mono : p ≤ q
  total : load S q ≤ load S p + m
  cost : k + (stems H h c).card + paid S H w t p ≤
    (stems H h b).card + light m + paid S H w t q
  use : ∀ {d U V}, Future S w e t q d U V → i ∈ U →
    due S t d p + m ≤ due S t d q

theorem Fit.donate (D : SetUp S H w e n h t a) (g : Mem ℕ) (r : i < l) {p : Mem ℕ} {b : Pin}
    (z : Fit S H w e n h t p b) (m : ℕ) (v : 0 < m → i ∈ S) :
    ∃ q c k, March l (step w e t a h g) (i,p,b,m) (i,q,c,0) k ∧
      Donated S H w e n h t p q b c k i m := by
  by_cases hm : 0 < m
  · have y := z.turn D (v hm) hm
    generalize eq : move w e t a h i (p,b,m) = x at y
    obtain ⟨q,c,s⟩ := x
    obtain ⟨z₀,z₁,z₂,z₃,z₄,z₅⟩ := y
    dsimp only [coins] at *
    obtain ⟨f,d₀,j,x₀,y₀⟩ := z₀.donate D g r s (fun _ => v hm)
    refine ⟨f,d₀,j+1,.cons r ?_,y₀.fit,z₁.trans y₀.mono,?_,?_,?_⟩
    · rw [step,ite_eq_left (show live (p,b,m) = true from decide_eq_true hm)]
      dsimp only; rw [eq]; exact x₀
    · exact y₀.total.trans (by omega)
    · have := y₀.cost; omega
    intro d U V u s₀
    have f₁ := z₅ (u.down (z₁.trans y₀.mono)) s₀
    have := y₀.use u s₀
    omega
  have h₀ : m = 0 := by omega
  subst m
  exact ⟨p,b,0,.nil _,z,le_rfl,by simp,by simp [light],by simp⟩
termination_by (m,(stems H h b).card)
decreasing_by
  rcases z₂ with u|⟨u,l⟩
  · exact Prod.Lex.left _ _ u
  change s = m at u; rw [u];exact Prod.Lex.right _ l


end NR15.Sponsor
