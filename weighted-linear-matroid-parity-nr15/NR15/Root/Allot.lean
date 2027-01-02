import NR15.Root.Populate

/-! Charging each dense DFS in units of color-specific samples. -/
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

def per (x : Surface F) (χ : I → Bool) (a : ℕ) (i : I) :=
  take a (side (weights x) (!(χ i)))
def total (x : Surface F) (χ : I → Bool) (a : ℕ) :=
  (listAll x).1 + ∑ i, per x χ a i
def budget (n m : ℕ) := 32*(ticks n+1)*(m+1)
def fuel (n a : ℕ) := 32*(n+3)*(n+n*(2*a+1)+1)+16*n*n
def chargeAt (x : Surface F) (a : ℕ) := Many.fee (bounds x a) (cap x)

theorem Prepared.cost (p : Prepared K L e χ U k x δ) (a : ℕ) (i : I) :
    credit (cap x) (chargeAt x a) (Forest.size (dense x a).1 (e i)) (records x a (e i)) ≤
      17+((near x (e i)).1 * ticks (cap x)) + (2+6*ticks (cap x))*per x χ a i := by
  let R := record x a (e i)
  let B := per x χ a i
  have y : R.2.2.1 ≤ (near x (e i)).1 + B ∧
      chargeAt x a R.2.1 ≤ 1+2*B+5*ticks (cap x)*B := by
    unfold R record
    split
    · simp [chargeAt,Many.fee,bounds,opposite,p.color,B,per]
    next h =>
      have v : (heap x (e i)).1 * opposite x (e i) ≤ 2*a := by
        exact le_of_not_gt (fun g => h (decide_eq_true g))
      have m : (heap x (e i)).1 ≤ B := by
        have z := (Nat.le_div_iff_mul_le (p.positive (!(col x (e i))))).mpr v
        unfold B per
        rw [p.color] at z
        unfold take
        omega
      simp only [Stack.cat_len,chargeAt,Many.fee,ite_true]
      omega
  have u : busy R ≤ 16 := by unfold busy; split <;> omega
  let s := Forest.size (dense x a).1 (e i)
  have t := Nat.mul_le_mul y.1 (show depth (cap x) s ≤ ticks (cap x) from Nat.sub_le _ _)
  rw [records,Stack.spread_on (p.present _)]
  change credit (cap x) (chargeAt x a) s R ≤ 17+_+_*B
  unfold credit
  rw [Nat.add_mul] at t
  rw [Nat.add_mul,mul_assoc,Nat.mul_comm (ticks _)] 
  rw [mul_assoc,Nat.mul_comm (ticks _)] at y
  omega

theorem Prepared.reserve (p : Prepared K L e χ U k x δ) (a : ℕ) :
    vault (cap x) (chargeAt x a) e id (dense x a) + 5*(listAll x).1 + 4 ≤
      budget (cap x) (total x χ a) := by
  have h : roots e id = names e := by simp [roots]
  unfold vault
  rw [h,names,sum_image p.inj.injOn]
  have v := sum_le_sum (s:=univ) (fun i _ => p.cost a i)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_mul,← mul_sum,
    ← p.size_eq] at v
  unfold budget total
  change (∑ i, credit (cap x) (chargeAt x a) (Forest.size (dense x a).1 (e i)) (records x a (e i))) + _ + _ ≤ _
  have z (C N H M T : ℕ) (w : H ≤ 2*N) (h : C ≤ N*17 + H*T + (2+6*T)*M) :
      C+5*N+4 ≤ 32*(T+1)*(N+M+1) := by
    nlinarith [Nat.mul_le_mul_right T w,Nat.zero_le (T*M),Nat.zero_le (T*N)]
  exact z _ _ _ _ _ p.sparse v

theorem Prepared.bound (p : Prepared K L e χ U k x δ) (a : ℕ) :
    budget (cap x) (total x χ a) + Many.balance U (frame x a) r ≤ fuel (cap x) a := by
  have g : (listAll x).1 ≤ cap x := p.all.2.trans_le p.size
  have h : total x χ a ≤ cap x + cap x*(2*a+1) := by
    refine Nat.add_le_add g ((sum_le_sum (g:=fun _ => 2*a+1) (fun _ _ =>
      Nat.add_le_add_right (Nat.div_le_self _ _) _)).trans ?_)
    rw [sum_const,card_univ,smul_eq_mul,← p.size_eq]
    exact Nat.mul_le_mul_right _ g
  have y (c : Bool) : cells (U c) (Many.size (frame x a) c) (r c) ≤ 2*cap x*cap x :=
    (cells_le ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((p.setup a).depth _)) (p.width _))
  refine Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (tick_bounds (cap x)).2 1)) (Nat.add_le_add_right h 1)) ?_
  unfold Many.balance
  nlinarith [y true,y false]

end NR15.Root.DNS.Chain
