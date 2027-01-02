import NR15.Root.Attempt

/-! Integral units for a rectangular table. A black axis costs N and
a white axis R; no rounding or logarithmic factor enters a trial. -/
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

def area (x : Surface F) := (weights x).1 * (weights x).2
def volume (x : Surface F) (χ : I → Bool) := mass (weight x χ) univ
def base (x : Surface F) := (weights x).1
def perRate (x : Surface F) (χ : I → Bool) :=
  16384*(ticks (cap x)+1)*volume x χ

theorem unit_area (x : Surface F) (χ : I → Bool) (i : I) :
    weight x χ i * side (weights x) (!(χ i)) = area x := by
  cases h : χ i <;> simp [area,weight,h,side,mul_comm]

theorem per_le (x : Surface F) (χ : I → Bool) (a : ℕ)
    (q : (weights x).2 ≤ base x) (b : base x ≤ a) (i : I) :
    (1+per x χ a i)*area x ≤ 4*a*weight x χ i := by
  let v := side (weights x) (!(χ i))
  have h : v ≤ a := by
    cases y : χ i <;> simp [v,y,side]
    · exact b
    exact q.trans b
  have d : (1+per x χ a i)*v ≤ 4*a := by
    change (1+(2*a/v+1))*v ≤ 4*a
    simp only [Nat.add_mul,Nat.one_mul]
    have j := Nat.div_mul_le_self (2*a) v
    omega
  exact le_trans (le_of_eq (show (1+per x χ a i)*area x =
    (1+per x χ a i)*v*weight x χ i by rw [← unit_area x χ i]; unfold v; ring))
    (Nat.mul_le_mul_right _ d)

theorem Prepared.total_le (p : Prepared K L e χ U k x δ)
    (q : (weights x).2 ≤ base x) (b : base x ≤ a) :
    total x χ a * area x ≤ 4*a*volume x χ := by
  have h := sum_le_sum (s:=univ) (fun i _ => per_le x χ a q b i)
  rw [← sum_mul,← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_one,
    ← p.size_eq] at h
  exact h

theorem Prepared.charge_le [Nonempty I] (p : Prepared K L e χ U k x δ)
    (q : (weights x).2 ≤ base x) (b : base x ≤ a) :
    chargeTrial (cap x) (total x χ a)*area x ≤ a*perRate x χ := by
  have t : 0 < total x χ a := lt_of_lt_of_le (by rw [p.size_eq]; exact Fintype.card_pos)
    (show (listAll x).1 ≤ total x χ a from Nat.le_add_right _ _)
  have u : (total x χ a+1)*area x ≤ 2*(4*a*volume x χ) := by
    rw [← mul_assoc]
    have c := Nat.mul_le_mul_right (area x) (by omega : total x χ a+1 ≤ 2*total x χ a)
    rw [mul_assoc] at c
    rw [mul_assoc 2]
    exact c.trans (Nat.mul_le_mul_left 2 (p.total_le q b))
  rw [chargeTrial,mul_assoc]
  exact (Nat.mul_le_mul_left _ u).trans_eq (by unfold perRate; ring)

theorem Prepared.upper (p : Prepared K L e χ U k x δ) (q : (weights x).2 ≤ base x) :
    volume x χ ≤ cap x * base x := by
  have g (i : I) (_ : i ∈ univ) : weight x χ i ≤ base x := by
    cases y : χ i <;> simp [weight,y,side]
    · exact q
    exact le_rfl
  refine (sum_le_sum g).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,← p.size_eq,p.all.2]
  exact Nat.mul_le_mul_right _ p.size

end NR15.Root.DNS.Chain
