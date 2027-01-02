import NR15.Tier.Price

/-! The earliest exposed label is in the strict greedy profile. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open Module Finset Active Incidence Factorization
variable {F R I : Type} [Field F] [DecidableEq I] [Fintype R]
  (A : I × Bool → R → F) (key : Label I → ℤ)

theorem hit (d : Dual F (Space F R I)) {x : Label I}
    (a : Lead key (d ∘ vector A) x) : x ∈ (standard A key).good := by
  intro ground
  have beforeKer : before F (vector A) key x ≤ LinearMap.ker d := by
    apply before_le
    intro y t
    exact LinearMap.mem_ker.mpr (by_contra (fun n => t.not_ge (a.2 y n)))
  exact a.1 (LinearMap.mem_ker.mp (beforeKer ground))

def observeRow (d : Finset I) (y : Label I) : Dual F (Space F R I) where
  toFun x := ∑ i ∈ d, productAt A i x (vector A y)
  map_add' x z := by
    simp only [productAt,Prod.fst_add,LinearMap.add_apply,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp [productAt,smul_eq_mul,Finset.mul_sum,mul_add,mul_assoc]

def observeCol (d : Finset I) (x : Label I) : Dual F (Space F R I) where
  toFun y := ∑ i ∈ d, productAt A i (vector A x) y
  map_add' y z := by
    simp only [productAt,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c y := by
    simp [productAt,smul_eq_mul,Finset.mul_sum,mul_add,mul_left_comm]

theorem leading (d : Finset I) (x y : Label I)
    (h : (standard A key).FirstAt d (key x + key y))
    (n : (standard A key).amount d x y ≠ 0) :
    x ∈ (standard A key).good ∧ y ∈ (standard A key).good := by
  refine ⟨hit A key (observeRow A d y) ⟨n,?_⟩,hit A key (observeCol A d x) ⟨n,?_⟩⟩
  · exact fun z u => le_of_not_gt (fun g => u (h z y (add_lt_add_left g _)))
  · exact fun z u => le_of_not_gt (fun g => u (h x z (add_lt_add_right g _)))

variable [Fintype I]

def Linked : Prop :=
  ∀ d : Finset I, d.Nonempty → d ≠ univ → ∃ x y, (standard A key).amount d x y ≠ 0

theorem laws (price : Price key) (links : Linked A key) : (standard A key).Laws where
  strict := price.strict
  ties _ _ := price.ties _ _ _ _
  roles _ _ _ := roles A key
  balanced := balanced A key price
  zero := zero A key
  linked := links
  leading := leading A key

end NR15.Tier.Exterior
