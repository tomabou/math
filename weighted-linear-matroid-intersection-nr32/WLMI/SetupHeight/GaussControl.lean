import WLMI.SetupHeight.GaussSites

/-! # A uniform height for the operands at every recursive quadrant -/
noncomputable section
namespace WLMI.GaussBits
open Height PivotBits WLMI.TallBits Gauss Twin
variable {n r m k s a b u t : ℕ} {A B X : Sq ℚ n} {Y : Sq ℚ r}

/-- An upper bound for both the local matrix and its partial inverse. -/
def width (s u : ℕ) :=
  PivotBits.budget rational s u +
    PivotBits.budget rational (s+s) (PivotBits.budget rational s u)

/-- This also covers both products before the final append multiplication. -/
def cap (s u : ℕ) := 3*(width s u+s+1)

theorem raise_table {M : Mat ℚ n m} (ha : Table rational M a) (hab : a ≤ b) :
    Table rational M b := by
  obtain ⟨d,hd,hg,he⟩ := ha
  exact ⟨d,hd,rational.mono hab hg,fun i j => rational.mono hab (he i j)⟩

theorem matrix_height (hs : r ≤ s) (hy : Table rational Y u)
    (ha : PivotBits.Local Y A) :
    Table rational A (PivotBits.budget rational s u) := by
  have ht := ha.bound hy
  rw [Fintype.card_fin] at ht
  exact raise_table ht (Nat.mul_le_mul hs (Nat.add_le_add_left hs _))

theorem local_height (hs : r ≤ s) (hy : Table rational Y u)
    (ha : PivotBits.Local Y A) : Table rational A (width s u) :=
  raise_table (matrix_height hs hy ha) (Nat.le_add_right ..)

theorem partial_height (hs : r ≤ s) (hy : Table rational Y u)
    (ha : PivotBits.Local Y A) (hn : n ≤ s) (hb : Sequential A B) :
    Table rational B (width s u) := by
  have h₂ := Nat.add_le_add hn hn
  apply raise_table (hb.bound (matrix_height hs hy ha))
  exact (Nat.mul_le_mul h₂ (Nat.add_le_add_left h₂ _)).trans (Nat.le_add_left ..)

theorem product_height (ha : Table rational A a) (hb : Table rational B b) :
    Table rational (A*B) (a+b+n) := by
  have hh := PivotBits.product ha hb
  rw [Fintype.card_fin] at hh
  exact hh

theorem complement (ha : Table rational A a) : Table rational (1-A) (a+1) := by
  obtain ⟨d,hd,hb,h⟩ := ha
  refine ⟨d,hd,rational.mono (Nat.le_succ _) hb,?_⟩
  intro i j
  rw [Matrix.sub_apply,mul_sub,sub_eq_add_neg]
  apply rational.plus _ (rational.neg (h i j))
  rw [Matrix.one_apply]
  split
  · rw [mul_one]; exact hb
  · rw [mul_zero]; exact rational.zero _

def Products (P : MM.Product ℚ n n n t) (s u k : ℕ) : Prop :=
  ∀ A B : Sq ℚ n, Table rational A (cap s u) → Table rational B (cap s u) →
    Runs k (tree P.program) (.prod (encoded A) (encoded B)) (encoded (A*B))

theorem Products.run {P : MM.Product ℚ n n n t} (h : Products P s u k)
    (ha : Table rational A a) (hb : Table rational B b)
    (h₁ : a ≤ cap s u) (h₂ : b ≤ cap s u) :
    Runs k (tree P.program) (.prod (encoded A) (encoded B)) (encoded (A*B)) :=
  h _ _ (raise_table ha h₁) (raise_table hb h₂)

structure Certified (E : Engine ℚ n t) (s u k : ℕ) : Prop where
  sweeps : ScalarSweeps E
  runs : ∀ {r} {Y : Sq ℚ r} {A : Sq ℚ n}, r ≤ s → Table rational Y u →
    PivotBits.Local Y A → Runs k (tree E.code.program) (encoded A) (encoded (E.inv A))

theorem certified_small (hk : width s u ≤ k) :
    Certified (small (K:=ℚ)) s u k := by
  refine ⟨Sequential.one,?_⟩
  intro r Y A hs hy ha
  exact singleton A (raise_table (local_height hs hy ha) hk)

theorem residual {P : MM.Product ℚ n n n t} (hp : Products P s u k)
    (hn : n ≤ s) (ha : Table rational A (width s u))
    (hb : Table rational B (width s u)) :
    Runs k (tree (residualCode P).program) (.prod (encoded A) (encoded B))
      (encoded (res A B)) := by
  have hc : width s u ≤ cap s u := by unfold cap; omega
  have h₁ := hp.run hb ha hc hc
  have h₂ := hp.run ha (product_height hb ha) hc (by unfold cap; omega)
  have f := left (k:=k) (encoded A) (encoded B)
  have g := right (k:=k) (encoded A) (encoded B)
  exact (f.pair ((f.pair ((g.pair f).seq h₁)).seq h₂)).seq (sub _ _)

end WLMI.GaussBits
end
