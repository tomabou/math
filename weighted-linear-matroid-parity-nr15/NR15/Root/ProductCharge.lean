import NR15.Root.Balanced

/-! The split bill has the product of the two child volumes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck Many
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Sides Bank}

  {x : Surface F} {δ : I → Finset I}

theorem Prepared.floor (p : Prepared K L e χ U k x δ) (q : (weights x).2 ≤ base x) :
    (listAll x).1*(weights x).2 ≤ volume x χ := by
  have g (i : I) (_ : i ∈ univ) : (weights x).2 ≤ weight x χ i := by
    cases y : χ i <;> simp [weight,y,side]
    exact q
  rw [p.size_eq,← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum g

theorem Prepared.simple [Nonempty I] (p : Prepared K L e χ U k x δ)
    (s : Splits K L δ χ x) (g : Proper L K S) :
    ((listAll x).1+1)*area x ≤ smaller x χ S*perRate x χ := by
  have y : base x ≤ smaller x χ S := le_min (s.lower _ g) (s.lower _ (proper_other s.skew g))
  have z := p.floor s.ratio
  have j : 0 < (listAll x).1 := p.size_eq.symm ▸ Fintype.card_pos
  have b := Nat.mul_le_mul_right (weights x).2 (show (listAll x).1+1 ≤ 2*(listAll x).1 by omega)
  rw [mul_assoc] at b
  have n := b.trans (Nat.mul_le_mul_left 2 z)
  rw [area,mul_left_comm,perRate]
  exact Nat.mul_le_mul y (n.trans (Nat.mul_le_mul_right _ (by omega)))

theorem min_product (a b : ℕ) : min a b*(a+b) ≤ 2*(a*b) := by
  rw [mul_add]
  nlinarith [Nat.mul_le_mul_right a (min_le_right a b),Nat.mul_le_mul_right b (min_le_left a b)]

def cross (x : Surface F) (χ : I → Bool) (S : Finset I) :=
  mass (weight x χ) S * mass (weight x χ) Sᶜ

theorem less (x : Surface F) (χ : I → Bool) (S : Finset I) :
    smaller x χ S * volume x χ ≤ 2*cross x χ S := by
  have h : mass (weight x χ) S + mass (weight x χ) Sᶜ = volume x χ := sum_add_sum_compl _ _
  rw [← h]
  exact min_product .. 

theorem Prepared.balanced [Nonempty I] (p : Prepared K L e χ U k x δ)
    (s : Splits K L δ χ x) (h : banks x U d r) :
    ∃ z : Sides Bank × Mask, ∃ q S c, banks x U z.1 q ∧
      Balanced (x,d) z (Engine.time (cap x) c) ∧
      Proper L K S ∧ Layers.Flag e S z.2 ∧ 0 < c ∧
      (c+funds U k q)*area x ≤
        funds U k r*area x + 163840*(ticks (cap x)+1)*cross x χ S := by
  obtain ⟨z,q,S,c,n,a,w,g,u,b,y⟩ := p.progress s h s.start
  obtain ⟨m,v,t⟩ := p.mark g
  let j := (listAll x).1+1
  refine ⟨(z.1.2,m),q,S,c+j,w,?_,g.2.1,t,by omega,?_⟩
  · have hi := p.upper s.ratio
    have h₁ : again z = false := by simp [again,g.1]
    have hl : Engine.time (cap x) c+1 ≤ Engine.time (cap x) (c+j) := by
      rw [show Engine.time (cap x) (c+j) = Engine.time (cap x) c + Engine.time (cap x) j by
        simp [Engine.time,Nat.mul_add]]
      exact add_le_add le_rfl (Engine.time_pos _ (Nat.succ_pos _))
    exact ⟨Engine.time_pos _ (by omega),z,_,⟨_,_,a,by dsimp [begin]; omega,h₁,le_rfl⟩,hl,
      rfl,_,v,Engine.time_mono _ (Nat.le_add_left _ _)⟩
  have a₁ : j*area x ≤ smaller x χ S*perRate x χ := p.simple s g.2.1
  have a₂ : 5*smaller x χ S*perRate x χ ≤ 163840*(ticks (cap x)+1)*cross x χ S := by
    have m := Nat.mul_le_mul_left (81920*(ticks (cap x)+1)) (less x χ S)
    exact (le_of_eq (by unfold perRate; ring)).trans (m.trans_eq (by ring))
  rw [Nat.mul_assoc 4] at y
  rw [Nat.mul_assoc 5] at a₂
  rw [Nat.add_right_comm,Nat.add_mul]
  omega

end NR15.Root.DNS.Chain
