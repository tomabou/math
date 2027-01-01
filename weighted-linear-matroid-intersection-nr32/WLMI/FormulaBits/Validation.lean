import WLMI.FormulaBits.Interpolation
import WLMI.ProductBits.Rows

/-!
# Partial sums in the formula identity test

Each partial matrix product is linear in the preceding matrix.
The two other factors of a summand in the six-index test are
stored entries of the recipe. The argument includes arbitrary
subsets of the summation indices and candidates that do not pass.
-/
noncomputable section
namespace WLMI.FormulaBits
open Height PivotBits ProductBits Design Finset Matrix
variable {K : Type} [Field K] {g : Gauge K} {B N H L : ℕ} {p : Recipe K N}
    {C S : K → Prop} {P : ℕ → Sq K H}

theorem product_gate (hp : ∀ k i j, C (P k i j)) (S : K → Prop) (m : ℕ) (i j : Fin H) :
    Gate S C (m*(H+1)) (compose P m i j) := by
  induction m generalizing i j with
  | zero =>
    rw [zero_mul,compose,Matrix.one_apply]
    exact Gate.indicator _
  | succ m ih =>
    rw [Nat.succ_mul,← add_assoc,compose,Matrix.mul_apply]
    have h := Gate.sum (S:=S) (C:=C) (t:=m*(H+1)+1) univ
      (f:=fun k => compose P m i k * P m k j) fun k _ => by
        rw [mul_comm _ (P m k j)]
        exact (ih i k).mul (hp _ _ _)
    rw [card_univ,Fintype.card_fin,add_right_comm] at h
    exact h

theorem product_partial (hp : ∀ k i j, C (P k i j)) (S : K → Prop)
    (m : ℕ) (i j : Fin H) (s : Finset (Fin H)) :
    Gate S C ((m+1)*(H+1)) (∑ k ∈ s, compose P m i k * P m k j) := by
  have h := Gate.sum (S:=S) (C:=C) (t:=m*(H+1)+1) s
    (f:=fun k => compose P m i k * P m k j) fun k _ => by
      rw [mul_comm _ (P m k j)]
      exact (product_gate hp S m i k).mul (hp _ _ _)
  have le := card_le_univ s
  rw [Fintype.card_fin] at le
  exact h.mono (by rw [Nat.succ_mul]; omega)

theorem validation_partial (hp : ∀ k i j, C (P k i j)) (S : K → Prop)
    {U V : Sq K H} (hu : ∀ i j, C (U i j)) (hv : ∀ i j, C (V i j))
    (m : ℕ) (a b c : Fin H) (s : Finset (Fin H)) :
    Gate S C (m*(H+1)+2+H) (∑ i ∈ s, compose P m i a * U i b * V i c) := by
  have h := Gate.sum (S:=S) (C:=C) (t:=m*(H+1)+2) s
    (f:=fun i => compose P m i a * U i b * V i c) fun i _ => by
      rw [mul_comm _ (V i c),mul_comm _ (U i b)]
      exact ((product_gate hp S m i a).mul (hu _ _)).mul (hv _ _)
  have le := card_le_univ s
  rw [Fintype.card_fin] at le
  exact h.mono (Nat.add_le_add_left le _)

/-- Prefixes of the products, their partial sums, and partial sums of
the trilinear test. The insidePair addresses are arbitrary here. -/
def TestCells (hn : 0 < N) (p : Recipe K N) (H L : ℕ) (x : K) :=
  let P := plates H hn p.2.1
  let U := square H hn p.2.2.1
  let V := square H hn p.2.2.2
  (∃ m ≤ L, ∃ i j, compose P m i j = x) ∨
  (∃ m < L, ∃ i j s, (∑ k ∈ s, compose P m i k * P m k j) = x) ∨
  (∃ a b c s, (∑ i ∈ s, compose P L i a * U i b * V i c) = x)

theorem validation (hn : 0 < N) (h : RecipeHeight g p B) (H L : ℕ) :
    Joint g (TestCells hn p H L) ((L*(H+1)+2+H)*(B+g.loss+1)) := by
  have hp : ∀ k i j, RecipeCells p (plates H hn p.2.1 k i j) :=
    fun k i j => .inl ⟨_,_,_,rfl⟩
  have hu : ∀ i j, RecipeCells p (square H hn p.2.2.1 i j) :=
    fun i j => .inr (.inl ⟨_,_,rfl⟩)
  have hv : ∀ i j, RecipeCells p (square H hn p.2.2.2 i j) :=
    fun i j => .inr (.inr ⟨_,_,rfl⟩)
  rw [← zero_add ((L*(H+1)+2+H)*_)]
  apply (empty g).advance h
  rintro x (⟨m,hm,i,j,rfl⟩ | ⟨m,hm,i,j,s,rfl⟩ | ⟨a,b,c,s,rfl⟩)
  · exact (product_gate hp _ m i j).mono ((Nat.mul_le_mul_right _ hm).trans (by omega))
  · exact (product_partial hp _ m i j s).mono
      ((Nat.mul_le_mul_right _ (show m+1 ≤ L from hm)).trans (by omega))
  · exact validation_partial hp _ hu hv L a b c s

end WLMI.FormulaBits
