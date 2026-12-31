import NR53.OrdinaryComplete
import NR53.FeedCost

/-! Nonnegative slack survives a zero-price exchange. The test
uses a single Cramer column and works over arbitrary fields. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew Wedge
variable {F : Type} [Field F] {r p m : ℕ} {A B : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
  {a : Fin r → ℤ} {b : Fin p × Bool → ℤ} {w : Fin p → ℤ} {L : Prices r m}

theorem cramer_nonzero {X : Matrix (Fin r) (Fin r) F} (h : IsUnit X)
    (c : Fin r → F) (i : Fin r) (q : (X⁻¹ *ᵥ c) i ≠ 0) :
    IsUnit (X.updateCol i c) := by
  have y := (isUnit_iff_isUnit_det _).mp h
  rw [isUnit_iff_isUnit_det,← cramer_apply,cramer_eq_adjugate_mulVec,isUnit_iff_ne_zero]
  intro v
  apply q
  rw [nonsing_inv_apply X y,smul_mulVec,Pi.smul_apply,v,smul_zero]

theorem cramer_price (X : Matrix (Fin r) (Fin r) F) (h : IsUnit X)
    (u v : Fin r → ℤ) (t : (∑ i, u i) + ∑ j, v j = 0)
    (a : ∀ i j, X i j ≠ 0 → 0 ≤ u i + v j)
    (c : Fin r → F) (z : ℤ) (b : ∀ i, c i ≠ 0 → 0 ≤ u i + z)
    (i : Fin r) (q : (X⁻¹ *ᵥ c) i ≠ 0) : 0 ≤ -v i + z := by
  have e (k j) : X.updateCol i c k j ≠ 0 → 0 ≤ u k + Function.update v i z j := by
    by_cases l : j = i
    · subst j; simpa [updateCol_apply] using b k
    · simpa [updateCol_apply,l] using a k j
  have y := (bi_price _ _ _ e).1
    ((bi_regular _).mpr ⟨linearIndependent_cols_iff_isUnit.mpr (cramer_nonzero h c i q),rfl⟩)
  rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase] at y
  have := sum_erase_add univ v (mem_univ i)
  omega

def columnFee (a : Fin r → ℤ) (b : Fin p × Bool → ℤ) :=
  Sum.elim b (fun i => -a i)

theorem tight_total (h : Axial A w B a b) (v : ∀ i, a i = -(2*L.price i))
    (q : Tight A w L ∅ univ J S) (e : LocalAxes J S ≃ Fin r) :
    (∑ i, a i) + (∑ i, columnFee a b (old e i)) = 0 := by
  have f := h.total v J S
  rw [q.exactCost,mul_zero,sum_coe_sort] at f
  have y : (∑ i, columnFee a b (old e i)) =
      ∑ i, columnFee a b (ids J S i) := Equiv.sum_comp e.symm (fun i => columnFee a b (ids J S i))
  rw [y,Fintype.sum_sum_type]
  change (∑ i, a i) + ((∑ j : ↥J × Bool, b (j.1.val,j.2)) + ∑ j : ↥S, -a j.val) = 0
  rw [sum_neg_distrib,sum_coe_sort]
  have := sum_compl_add_sum S a
  omega

theorem tight_contact (h : Axial A w B a b) (v : ∀ i, a i = -(2*L.price i))
    (q : Tight A w L ∅ univ J S) (e : LocalAxes J S ≃ Fin r)
    (i : Fin r) (j : Fin p × Bool) (d : chart B e i j ≠ 0) :
    0 ≤ -columnFee a b (old e i) + b j := by
  have u : Completed B J S := (same_completed h.plane J S).mpr q.basis
  apply cramer_price (base B e) (base_unit u e) a _ (tight_total h v q e) _
    (B.col j) _ (fun i => h.contact i j) i d
  intro k l
  change ground B (old e l) k ≠ 0 → 0 ≤ a k + columnFee a b (old e l)
  cases old e l with
  | inl t => exact h.contact k t
  | inr t =>
    by_cases h : k = t
    · subst k; simp [columnFee]
    · simp [ground,h]

/-! Give the post-exchange chart its signed axis prices. Both
basic legs flip sign and the artificial dummies stay at price zero. -/
section
open Front Skew.Hubs
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}

def endFee (J : Selection p) (S : Selection r) (a : Fin r → ℤ) (b : Fin p × Bool → ℤ)
    (z : End p S) :=
  Sum.elim (fun i => if i ∈ J then -b (i,z.2) else b (i,z.2))
    (fun i : ↥S => if z.2 then 0 else a i.val) z.1

theorem fee_basic (a : Fin r → ℤ) (b : Fin p × Bool → ℤ) (i : LocalAxes J S) :
    endFee J S a b (rowEnd p i) = -columnFee a b (ids J S i) := by
  rcases i with ⟨j,c⟩|j
  · simp [rowEnd,realName,endFee,columnFee,ids,j.property]
  · simp [rowEnd,unitName,endFee,columnFee,ids]

theorem fee_split (J : Selection p) (z : End p S) :
    (∃ i : LocalAxes J S, z = rowEnd p i) ∨
      (∃ j, j ∉ J ∧ ∃ c, z = realName j c) ∨ dummy z := by
  rcases z with ⟨i|i,c⟩
  · by_cases h : i ∈ J
    · exact Or.inl ⟨.inl (⟨i,h⟩,c),rfl⟩
    · exact Or.inr (Or.inl ⟨i,h,c,rfl⟩)
  · cases c
    · exact Or.inl ⟨.inr i,rfl⟩
    · exact Or.inr (Or.inr ⟨rfl,i,rfl⟩)

theorem signed_price (t : Axial A w B a b) (v : ∀ i, a i = -(2*L.price i))
    (q : Tight A w L ∅ univ J S) (h : Physical B e R place g)
    (sur : Function.Surjective place) (d : InputOK R x.1)
    (y : ∀ z : End p S, x.2 (place z).val = endFee J S a b z) :
    SignedChart B e w L R place g x := by
  have l (i : LocalAxes J S) {j} (u : j ∉ J) (c : Bool)
      (f : D.B (place (rowEnd p i)) (place (realName j c)) ≠ 0) :
      0 ≤ endFee J S a b (rowEnd p i) + endFee J S a b (realName j c) := by
    rw [h.rect _ _ u] at f
    have z := tight_contact t v q e _ _ f
    rw [old,Function.comp_apply,Equiv.symm_apply_apply] at z
    rw [fee_basic]
    simpa [endFee,realName,u] using z
  refine ⟨h,d,?_,?_,?_⟩
  · intro i j f
    obtain ⟨u,rfl⟩ := sur i
    obtain ⟨z,rfl⟩ := sur j
    rw [y,y]
    have r : ¬dummy u := fun q => f (h.isolated.silent _ ((h.mask _).mpr q) _)
    have r' : ¬dummy z := fun q => f (by
      rw [D.form.entry,h.isolated.silent _ ((h.mask _).mpr q),neg_zero])
    have o (w : End p S) (a : ¬ dummy w) :
        (∃ i : LocalAxes J S, w = rowEnd p i) ∨ ∃ j, j ∉ J ∧ ∃ c, w = realName j c :=
      (fee_split J w).imp_right (fun g => g.resolve_right a)
    rcases o u r with ⟨i,rfl⟩|⟨i,yi,c,rfl⟩ <;>
      rcases o z r' with ⟨j,rfl⟩|⟨j,yj,l',rfl⟩
    · exact (f (h.rows _ _)).elim
    · exact l i yj l' f
    · rw [add_comm]
      exact l j yi c (by rwa [D.form.entry,neg_ne_zero])
    · exact (f (h.cols _ _ yi yj _ _)).elim
  · intro i f
    obtain ⟨z,rfl⟩ := sur i
    have d := (h.mask z).mp (by by_contra t; exact f (h.isolated.offGate _ t))
    rw [y]
    rcases z with ⟨i,c⟩
    obtain ⟨rfl,i,rfl⟩ := (show c = true ∧ ∃ j, i = .inr j from d)
    rfl
  · funext i
    simp only [pairPrice,evalAt,h.tip_slot,h.hub_slot,y]
    rcases i with j|j
    · simp only [endFee,charge,Sum.elim_inl]
      split <;> linarith [t.sum j]
    · simp [endFee,charge,v]

/-! Address-level placement of a pivoted chart. The inverse of
the singleton list is obtained by explicitly scanning its IDs. -/
section
variable {o : Roster} {u v : Mem ℤ}

def pivotCell (o : Roster) (u v : Mem ℤ) (j : ℕ) :=
  if j < 2*o.1.1 then 0-v (2*o.1.2 (j/2) + j%2)
  else if j < rowCount o then
    (if j%2 = 1 then 0 else u (o.2.1.2 (j/2-o.1.1)))
  else v (realCol o j)

def pivotCosts (o : Roster) (u v : Mem ℤ) := tab 0 (count o) (pivotCell o u v)

def slots (r : ℕ) (o : Roster) :=
  let h := Refine.last o.2.1.2 o.2.1.1
  tab 0 r (fun i => 2*(o.1.1+h i))

namespace Order
variable (l : Order J S o)

theorem inverse (i : ↥S) :
    Refine.last o.2.1.2 o.2.1.1 i.val.val = (l.units i).val := by
  have q := Refine.last_mem o.2.1.2 (l.units i).isLt
  rw [l.atUnit] at q
  obtain ⟨j,v⟩ := l.units.surjective ⟨_,q.1⟩
  have b := l.atUnit j
  rw [v] at b
  have t : i = j := Subtype.ext (Fin.ext (q.2.symm.trans b))
  subst j
  exact (congrArg Fin.val v).symm

theorem slot (i : ↥S) :
    slots r o i.val.val = (l.place (unitName p i)).val := by
  simp [slots,l.inverse,unitName,place_val,number,leg]

theorem pivot_cost (u v : Mem ℤ) (z : End p S) :
    pivotCosts o u v (l.place z).val =
      endFee J S (fun i => u i.val) (fun j => v (2*j.1.val+leg j.2)) z := by
  rw [pivotCosts,tab_in _ _ (l.place z).isLt,pivotCell]
  rcases z with ⟨j|j,c⟩
  · by_cases e : j ∈ J
    · let i : ↥J := ⟨j,e⟩
      let k := (l.pairs i).val
      have q : k < o.1.1 := (l.pairs i).isLt
      have m : (l.place (realName j c)).val = 2*k+leg c := by
        simp [realName,place_val,number,e,k,i]
      unfold realName at m
      have a : 2*k+leg c < 2*o.1.1 ∧ (2*k+leg c)/2 = k ∧ (2*k+leg c)%2 = leg c := by
        cases c <;> simp [leg] <;> omega
      rw [m,ite_eq_left a.1,a.2.1,a.2.2]
      simp [k,l.atPair,i,endFee,e]
    · obtain ⟨t,h⟩ := l.col_loc j e c
      unfold realName at t h
      have r : 2*o.1.1 ≤ rowCount o := by unfold rowCount; omega
      rw [ite_eq_right (not_lt.mpr (r.trans t)),ite_eq_right (not_lt.mpr t),h]
      simp [endFee,e]
  · let k := (l.units j).val
    have b : k < o.2.1.1 := (l.units j).isLt
    have e : (l.place (.inr j,c)).val = 2*(o.1.1+k)+leg c := rfl
    have a : (o.1.1+k)*2+leg c < rowCount o := by
      unfold rowCount; cases c <;> simp [leg] <;> omega
    rw [e,ite_eq_right (by omega),ite_eq_left (by omega)]
    have q : (2*(o.1.1+k)+leg c)/2-o.1.1 = k ∧
        (2*(o.1.1+k)+leg c)%2 = leg c := by cases c <;> simp [leg]; omega
    rw [q.1,q.2]
    cases c <;> simp [leg,k,l.atUnit,endFee]

end Order

end

end

end NR53.Ordinary
