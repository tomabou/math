import FastLDMI.Tier.WeakPrice.Track

/-! # Lifting positive length branches over the two synthetic positions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}


def joined (σ : V → V) (h : V) (c : V → Prop) (i : V) :=
  c (if σ i = i then h else i)

theorem joined_closed (σ : V → V) (h : V) (d : Closed g c) :
    Closed (seats σ g (g h)) (joined σ h c) := by
  intro i j e
  unfold joined
  apply d
  simpa only [apply_ite g,seats] using e

theorem rise_prices (p q : V → ℤ) (a : c i) (r : ∀ j, c j → σ j ≠ j)
    (l : ℤ) (h : V) :
    ∃ p', (σ h = h → p' = p) ∧
      raised (joined σ h c) i l (setPrice σ q p) = setPrice σ (raised c i l q) p' := by
  classical
  refine ⟨if c h then fun j => p j - l else p,?_,?_⟩
  · intro v; exact if_neg (fun b => r _ b v)
  ext j
  by_cases u : σ j = j
  · have d : j ≠ i := fun b => r _ (b ▸ a) u
    simp only [raised,Sectional.extend,joined,setPrice,if_pos u,grow,if_neg d]
    split_ifs <;> rfl
  simp only [raised,Sectional.extend,joined,setPrice,if_neg u,grow]

theorem Track.rise (v : Track σ g q k q₁ A X)
    (d : Closed k c) (a : c i) (r : ∀ j, c j → σ j ≠ j) (b : 0 ≤ l) :
    Track σ g q k (raised c i l q₁) A X := by
  refine ⟨v.first,v.last,v.merge,v.unit,v.fixed,v.aligned,?_⟩
  intro L J w r₀ h y
  obtain ⟨s,t,k₀⟩ := v.send h y
  obtain ⟨p,u,e⟩ := rise_prices s q₁ a r l h
  refine ⟨p,fun z => (u z).trans (t z),?_⟩
  rw [← e]
  exact k₀.raised (joined_closed _ _ d) i b

theorem send_start (v : Track σ g q k q₁ A X) (a : σ i = i)
    (d : Live (seats σ g i) L J (setPrice σ q p) w) :
    Live (seats σ k i) (cast A X L) J (setPrice σ q₁ p) w := by
  have y := v.send (L:=L) (J:=J) (w:=w) (r:=p) i
  rw [v.first.1 _ a,v.last.1 _ a] at y
  obtain ⟨s,t,k₀⟩ := y d
  rwa [t a] at k₀

end
end FastLDMI.Tier.WeakPrice
