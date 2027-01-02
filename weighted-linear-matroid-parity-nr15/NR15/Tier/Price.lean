import NR15.Tier.Contraction
import NR15.Tier.Interaction
import NR15.Tier.Threshold

/-!
A cofactor interaction is a scalar product on two legs. Its two
cancellations come from contracting the column blade, and exchanging
the pair between two labels of the same combined price.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Incidence
variable {F R I : Type} [Field F] [DecidableEq I] [Fintype R]

structure Price (key : Label I → ℤ) : Prop where
  strict : Function.Injective key
  ties : ∀ x y z w : Label I, key x + key y = key z + key w → ∀ i,
    (bits x i).toNat + (bits y i).toNat = (bits z i).toNat + (bits w i).toNat
  add : ∀ i x y, i ∉ x → i ∉ y → key x + key (insert i y) = key y + key (insert i x)

abbrev Space (F R I : Type) [Field F] := Dual F (R → F) × (I × Bool → F)

variable (A : I × Bool → R → F) (key : Label I → ℤ)

def vector (s : Label I) : Space F R I := (row A s, column A s)

def productAt (i : I) (x y : Space F R I) : F :=
  x.1 (A (i,false)) * y.2 (i,false) + x.1 (A (i,true)) * y.2 (i,true)

def standard : Data I F where
  key := key
  col s := decide (2 * s.card = Fintype.card R + 1)
  val i x y := productAt A i (vector A x) (vector A y)
  good := greedy F (vector A) key

theorem val_eq (i : I) (x y : Label I) :
    (standard A key).val i x y = row A x (A (i,false)) * column A y (i,false) +
      row A x (A (i,true)) * column A y (i,true) := rfl

theorem support {i : I} {x y : Label I} (n : (standard A key).val i x y ≠ 0) :
    i ∉ x ∧ i ∈ y := by
  constructor
  · intro h
    exact n (by simp [val_eq, row_kill _ _ h])
  · by_contra h
    exact n (by simp [val_eq, outside _ _ i h])

theorem row_role {x : Label I} {u : R → F} (n : row A x u ≠ 0) :
    (standard A key).col x = false := by
  have q : 2*x.card + 1 = Fintype.card R := by
    by_contra h
    exact n (by simp [row,h])
  simp [standard]
  omega

theorem column_role {y : Label I} {u : I × Bool} (n : column A y u ≠ 0) :
    (standard A key).col y = true := by
  classical
  simp [standard,column_size A y u n]

theorem roles {i : I} {x y : Label I} (n : (standard A key).val i x y ≠ 0) :
    (standard A key).col x = false ∧ (standard A key).col y = true := by
  rw [val_eq] at n
  by_cases t : row A x (A (i,false)) * column A y (i,false) = 0
  · rw [t,zero_add] at n
    exact ⟨row_role A key (left_ne_zero_of_mul n),column_role A key (right_ne_zero_of_mul n)⟩
  · exact ⟨row_role A key (left_ne_zero_of_mul t),column_role A key (right_ne_zero_of_mul t)⟩

theorem flip_val (i : I) (x y : Label I) (n : i ∉ x) (m : i ∉ y) :
    (standard A key).val i x (insert i y) + (standard A key).val i y (insert i x) = 0 := by
  rw [val_eq,val_eq,(row_column A x i n).1,(row_column A x i n).2,
    (row_column A y i m).1,(row_column A y i m).2]
  ring

variable [Fintype I]

theorem balanced (h : Price key) (i : I) (p : ℤ) :
    ∑ e ∈ (standard A key).layer p, (standard A key).val i e.1 e.2 = 0 := by
  let a := standard A key
  let U := (a.layer p).filter (fun e => i ∉ e.1 ∧ i ∈ e.2)
  have cut : ∑ e ∈ U, a.val i e.1 e.2 = ∑ e ∈ a.layer p, a.val i e.1 e.2 :=
    sum_filter_of_ne (fun e _ => support A key)
  refine cut.symm.trans ?_
  refine sum_involution (fun e _ => (e.2.erase i, insert i e.1)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨n,m⟩ := (mem_filter.mp he).2
    simpa only [insert_erase m] using flip_val A key i e.1 (e.2.erase i) n (notMem_erase _ _)
  · intro e he nz eq
    have b : e.2.erase i = e.1 := congrArg Prod.fst eq
    obtain ⟨n,m⟩ := (mem_filter.mp he).2
    have g : e.2 = insert i e.1 := by rw [← b,insert_erase m]
    rw [g,val_eq,(row_column A e.1 i n).1,(row_column A e.1 i n).2] at nz
    exact nz (by ring)
  · intro e he
    obtain ⟨u,n,m⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,notMem_erase _ _, mem_insert_self ..⟩
    change key (e.2.erase i) + key (insert i e.1) = p
    rw [← h.add _ _ _ n (notMem_erase _ _),insert_erase m]
    exact (mem_filter.mp u).2
  · intro e he
    obtain ⟨n,m⟩ := (mem_filter.mp he).2
    exact Prod.ext (erase_insert n) (insert_erase m)

theorem zero (x y : Label I) : (standard A key).amount univ x y = 0 :=
  column_full A y (row A x)

end NR15.Tier.Exterior
