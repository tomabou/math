import WLMI.ThreadBits.Powers

/-!
# A bound for every recorded nonlinear instruction of a fixed formula

The smaller-operand charge allows the entire proof to use a size estimate
for just one input matrix. The other matrix need not satisfy a bound.
-/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.Twin (tree)
open WLMI.Height WLMI.ProductBits
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {k m n a b c d G u h t q r v l : ℕ}
    {F : MM.Formula a b c d} {X : Tab K m k} {Y : Tab K k n}
    {A : Tab K r l} {D : Tab K l v}

/-- One additional layer pays for all lookup instructions even at depth zero. -/
def fee (F : MM.Formula a b c d) (h u : ℕ) :=
  u+(h+1)*Fixed.rate F*(Fixed.size F+C.g.loss+1)

theorem size_le (F : MM.Formula a b c d) (h u : ℕ) : Fixed.size F ≤ fee C F h u := by
  have hr : 1 ≤ Fixed.rate F := by unfold Fixed.rate; omega
  have h₁ : Fixed.size F+C.g.loss+1 ≤ (h+1)*Fixed.rate F*(Fixed.size F+C.g.loss+1) :=
    Nat.le_mul_of_pos_left (Fixed.size F+C.g.loss+1) (Nat.mul_pos (Nat.succ_pos h) hr)
  unfold fee
  omega

theorem fee_mono {h' v : ℕ} (F : MM.Formula a b c d) (hh : h ≤ h') (hv : u ≤ v) :
    fee C F h u ≤ fee C F h' v := by
  unfold fee
  gcongr

theorem active (hc : 0 < c) (hp : Fixed.Call F X Y t A D)
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u)
    (he : t ≤ h) :
    Table C.g (Matrix.of A) (fee C F h u) ∨ Table C.g (Matrix.of D) (fee C F h u) := by
  obtain ⟨_,ha,hd⟩ := hp.gates hc
  have le : u+t*Fixed.rate F*(Fixed.size F+C.g.loss+1) ≤ fee C F h u := by
    change u+t*Fixed.rate F*(Fixed.size F+C.g.loss+1) ≤ u+(h+1)*Fixed.rate F*(Fixed.size F+C.g.loss+1)
    gcongr
    omega
  rcases hf with hx|hy
  · left
    apply (PivotBits.joint_cells _).mp
    apply PivotBits.Joint.mono _ le
    apply ((PivotBits.joint_cells _).mpr hx).advance (Fixed.pool C.g (Fixed.size F))
    rintro _ ⟨i,j,rfl⟩
    exact ha i j
  · right
    apply (PivotBits.joint_cells _).mp
    apply PivotBits.Joint.mono _ le
    apply ((PivotBits.joint_cells _).mpr hy).advance (Fixed.pool C.g (Fixed.size F))
    rintro _ ⟨i,j,rfl⟩
    exact hd i j

theorem descent (F : MM.Formula a b c d) (g : MM.Growth a b c d G)
    (hc : 0 < c) (h : ℕ)
    (hr : r = a^h) (hv : v = b^h) (hl : l = c^h)
    (hp : Fixed.Call F X Y t A D)
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u)
    {H : ℕ} (he : t+h ≤ H) :
    C.safe (fee C F H u) (tree (MM.powers (K:=K) F g h).program) (inputs C A D) := by
  induction h generalizing t r v l with
  | zero =>
    rw [at_leaf]
    subst r v l
    exact elementary C (active C hc hp hf he)
  | succ h ih =>
    rw [at_step]
    rw [pow_succ'] at hr hv hl
    subst r v l
    apply join C _ _ _ _ (size_le ..)
    intro i
    exact ih rfl rfl rfl (hp.child i) (by omega)

theorem powers (F : MM.Formula a b c d) (g : MM.Growth a b c d G)
    (hc : 0 < c) (h : ℕ) (X : Tab K (a^h) (c^h)) (Y : Tab K (c^h) (b^h))
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F h u) (MM.powers F g h) X Y :=
  descent C F g hc h rfl rfl rfl Fixed.Call.root hf (by simp)

end WLMI.ThreadBits.Product
