import NR15.Root.Double

/-! Geometric payment with the exact cache carried between trials. -/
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

def smaller (x : Surface F) (χ : I → Bool) (S : Finset I) :=
  min (mass (weight x χ) S) (mass (weight x χ) Sᶜ)
def reports (K : Matrix I I F) (L : I → H) (e : I → ℕ) (S : Finset I) (z : Layers.Pick) :=
  z.1 = true ∧ Proper L K S ∧ ∃ r, Forest.Good (DNS.names e) z.2.2.1 r ∧ Layers.Flag e S (Layers.hit z r)

theorem combine {P A T R Q X c b U : ℕ}
    (h : (c+Q)*P ≤ A*T + R*P)
    (u : (b+X)*P + 2*A*T ≤ Q*P + U) :
    (c+b+X)*P + A*T ≤ R*P + U := by
  rw [Nat.add_mul] at h
  rw [Nat.add_mul,mul_assoc] at u
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem Prepared.progress [Nonempty I] (p : Prepared K L e χ U k x δ)
    (s : Splits K L δ χ x) {a : ℕ} {d : Sides Bank} {r : Bool → Index}
    (h : banks x U d r) (w : Rising L K x χ a) :
    ∃ z : Cursor F, ∃ q S c n, Walk seek (cursor x a d) z (Engine.time (cap x) c) n ∧
      banks x U z.1.2 q ∧ reports K L e S z.2 ∧ n ≤ volume x χ - a + 1 ∧
      0 < c ∧ (c+funds U k q)*area x + a*perRate x χ ≤
        funds U k r*area x + 4*smaller x χ S*perRate x χ := by
  obtain ⟨y,r',c,b,g,t,n,u⟩ := p.attempt s.skew s.symm h a
  have rate := p.charge_le s.ratio w.1
  have j : (c+funds U k r')*area x ≤ a*perRate x χ + funds U k r * area x :=
    (Nat.mul_le_mul_right _ u).trans (by rw [Nat.add_mul]; exact Nat.add_le_add_right rate _)
  have v : seek (cursor x a d) (update (cursor x a d) y) (Engine.time (cap x) c) :=
    ⟨rfl,Engine.time_pos _ n,y,g,rfl⟩
  rcases t with ⟨u',S,g',f⟩|⟨u',f⟩
  · refine ⟨_,r',S,c,1,.one v,b,?_,by omega,n,?_⟩
    · dsimp only [update]
      rw [ite_eq_left u']
      exact ⟨u',g',f⟩
    have u₁ := w.2 _ g'
    have u₂ := w.2 _ (proper_other s.skew g')
    have y := Nat.mul_le_mul_right (perRate x χ) (by unfold smaller; omega : 2*a ≤ 4*smaller x χ S)
    rw [Nat.mul_assoc] at y
    omega
  obtain ⟨a₁,w₁⟩ := f.progress s w
  have a₂ : 0 < a := (show 0 < base x from p.positive true).trans_le w.1
  obtain ⟨z,q,S,b',n',l,j',q',u₁,a₃,t₁⟩ := p.progress s b w₁
  refine ⟨z,q,S,c+b',n'+1,?_,j',q',by omega,by omega,combine j t₁⟩
  have m : update (cursor x a d) y = cursor x (2*a) y.1 := by simp [update,u',cursor]
  rw [m] at v
  rw [show Engine.time (cap x) (c+b') = Engine.time (cap x) c +
    Engine.time (cap x) b' by simp [Engine.time,Nat.mul_add]]
  exact .cons v l
termination_by volume x χ - a
decreasing_by omega

end NR15.Root.DNS.Chain
