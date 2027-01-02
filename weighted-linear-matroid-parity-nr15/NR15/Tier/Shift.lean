import NR15.Digit.Stage

/-! Uniform translation on all original pairs. The private rows of
an exact extended certificate move in the opposite direction, so that
the required pairs keep their zero charges. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Shift
open NR53 Finset Matrix Neat
variable {F : Type} [Field F] {r h p e : ℕ}
  {A : Mat F (r+h+h) (p+h)} {Y : Mat F r p}
  {w : Fin p → ℤ} {B : Selection p} {D : Prices (r+h+h) e}

def delta (m : ℕ) (i : ℕ) : ℤ := if i < m then -4 else 4

def prices (s : ℕ) (D : Prices (r+h+h) e) : Prices (r+h+h) e :=
  ⟨fun i => s*D.price i + delta (r+h) i.val,D.side,fun i => s * D.len i⟩

def fees (s : ℕ) (w : Fin p → ℤ) : Fin p → ℤ := fun i => s*w i - 4

theorem dist (s : ℕ) (D : Prices (r+h+h) e) (x y : Fin (r+h+h)) :
    (prices s D).dist x y = s*D.dist x y := by
  rw [Prices.edge,Prices.edge,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [prices,mul_ite]

theorem value (s : ℕ) (D : Prices (r+h+h) e) :
    Weak.lower (prices s D) = s * Weak.lower D - 4*r := by
  have d : ∑ i : Fin (r+h+h), delta (r+h) i.val = -4*(r:ℤ) := by
    rw [Fin.sum_univ_add]
    have a (i : Fin (r+h)) : delta (r+h) (Fin.castAdd h i).val = -4 :=
      ite_eq_left i.isLt
    have b (i : Fin h) : delta (r+h) (Fin.natAdd (r+h) i).val = 4 :=
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..))
    simp only [a,b]
    simp
    ring
  simp only [Weak.lower,cost,prices,Prices.total,Nat.cast_mul,sum_add_distrib,d,← mul_sum]
  ring

theorem ordinary (n : Neat A) (i : Fin p) (x : Fin (r+h+h)) (b : Bool)
    (a : A x (Fin.castAdd h i,b) ≠ 0) : delta (r+h) x.val = -4 := by
  induction x using Fin.addCases with
  | left x => exact ite_eq_left x.isLt
  | right x =>
    have u := congrArg Fin.val (n.own x _ b a)
    simp only [Fin.val_castAdd,Fin.val_natAdd] at u
    omega

theorem auxiliary (n : Neat A) (i : Fin h) (x : Fin (r+h+h)) (b : Bool)
    (a : A x (Fin.natAdd p i,b) ≠ 0) :
    delta (r+h) x.val = if b then 4 else -4 := by
  cases b
  · induction x using Fin.addCases with
    | left x => exact ite_eq_left x.isLt
    | right x => exact (a (n.blank x _)).elim
  · have t : A.col (Fin.natAdd p i,true) x ≠ 0 := a
    rw [n.last,Pi.basisFun_apply,Pi.single_apply] at t
    split at t
    next e =>
      subst x
      exact ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..))
    exact (t rfl).elim

theorem minor (n : Neat A) (s : ℕ) (i : Fin (p+h)) (x y : Fin (r+h+h))
    (a : minor2 A i x y ≠ 0) :
    Extra.pay h (fun j => 2*fees s w j) i =
      s*Extra.pay h (fun j => 2*w j) i + (delta (r+h) x.val + delta (r+h) y.val) := by
  have u : (A x (i,false) ≠ 0 ∧ A y (i,true) ≠ 0) ∨
      (A x (i,true) ≠ 0 ∧ A y (i,false) ≠ 0) := by
    contrapose! a
    unfold minor2
    have left : A x (i,false)*A y (i,true) = 0 := by
      by_cases m : A x (i,false) = 0
      · rw [m,zero_mul]
      rw [a.1 m,mul_zero]
    have right : A x (i,true)*A y (i,false) = 0 := by
      by_cases m : A x (i,true) = 0
      · rw [m,zero_mul]
      rw [a.2 m,mul_zero]
    rw [left,right,sub_zero]
  induction i using Fin.addCases with
  | left j =>
    rcases u with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [ordinary n j _ _ u,ordinary n j _ _ v] <;> simp [fees] <;> ring
  | right j =>
    rcases u with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [auxiliary n j _ _ u,auxiliary n j _ _ v] <;> simp

end NR15.Tier.Shift
