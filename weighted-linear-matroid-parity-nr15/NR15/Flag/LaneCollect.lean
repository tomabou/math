import NR15.Flag.LaneSlice

/-! Each nonzero summand is issued exactly once, in its dyadic
order lane or one of four price lanes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}


variable {z : Meta F} {d : Mem F} {v : F}

def collect (z : Meta F) (n t i : ℕ) (d : Mem F) (v : F) :=
  (∑ l ∈ range (n+1), slice z 0 (2^l) t i d v) +
  ∑ k ∈ range 4, slice z (k+2) 1 t i d v

def Current (z : Meta F) (i : ℕ) :=
  weight z.1 i ≠ 0 →
    z.1.2.2.1 i = slot z.1 i + 1 ∧ slot z.1 i < count z ∧
      rate z.1 i = grade z (slot z.1 i)

theorem order_sum (h : z.1.2.2.1 i = slot z.1 i + 1) (u : slot z.1 i < count z)
    (g : ¬ priced z (slot z.1 i)) (top : Nat.log 2 (count z+1) ≤ n) :
    (∑ l ∈ range (n+1), slice z 0 (2^l) t i d v) =
      weight z.1 i * d (wire z.1 (slot z.1 i)) := by
  obtain ⟨l,x,y⟩ := Ratio.level_exists (count z) (slot z.1 i)
  rw [sum_eq_single_of_mem l (mem_range.mpr (Nat.lt_succ_of_le (x.trans top)))]
  · rw [by_order,ite_eq_left ⟨h,u,y,g⟩]
  intro j _ p
  rw [by_order,ite_eq_right (fun q => p (Ratio.level_unique q.2.2.1 y))]

theorem no_order (g : priced z (slot z.1 i)) :
    (∑ l ∈ range (n+1), slice z 0 (2^l) t i d v) = 0 := by
  apply sum_eq_zero; intro j _
  rw [by_order,ite_eq_right (fun q => q.2.2.2 g)]

theorem matching (g : z.1.2.2.1 i = which (count z) k + 1) :
    slot z.1 i = which (count z) k := by
  rw [slot,g,Nat.add_sub_cancel]

theorem price_sum (h : z.1.2.2.1 i = slot z.1 i + 1) (u : slot z.1 i < count z)
    (w : rate z.1 i = grade z (slot z.1 i)) (g : priced z (slot z.1 i)) :
    (∑ k ∈ range 4, slice z (k+2) 1 t i d v) =
      weight z.1 i * d (wire z.1 (slot z.1 i)) := by
  rw [sum_eq_single_of_mem (Ratio.keyed (count z) (slot z.1 i))
    (mem_range.mpr (Ratio.small g))]
  · rw [by_price]
    simp only [priceHit,recover u]
    exact ite_eq_left ⟨⟨u,True.intro,g,w⟩,h⟩
  intro j _ p
  rw [by_price]
  apply ite_eq_right
  rintro ⟨a,e⟩
  apply p
  rw [matching e]
  exact a.2.1.symm

theorem no_price (g : ¬ priced z (slot z.1 i)) :
    (∑ k ∈ range 4, slice z (k+2) 1 t i d v) = 0 := by
  apply sum_eq_zero; intro j _
  rw [by_price]
  apply ite_eq_right
  rintro ⟨a,e⟩
  apply g
  rw [matching e]
  exact a.2.2.1

theorem total (g : Current z i) (top : Nat.log 2 (count z+1) ≤ n) :
    collect z n t i d v = weight z.1 i * d (wire z.1 (slot z.1 i)) := by
  by_cases w : weight z.1 i = 0
  · simp [collect,by_price,by_order,w]
  obtain ⟨b,x,y⟩ := g w
  unfold collect
  by_cases h : priced z (slot z.1 i)
  · rw [no_order h,zero_add,price_sum b x y h]
  rw [no_price h,add_zero,order_sum b x h top]

end NR15.Flag.Lane
