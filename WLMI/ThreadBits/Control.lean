import WLMI.ThreadBits.Sites

/-! # A uniform height for the operands at every recursive quadrant -/
noncomputable section
namespace WLMI.ThreadBits.Inverse
open Height PivotBits Gauss Twin
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {n r m k s a b u t : ℕ} {A B X : Sq K n} {Y : Sq K r}

/-- An upper bound for both the local matrix and its partial inverse. -/
def width (s u : ℕ) :=
  PivotBits.budget C.g s u +
    PivotBits.budget C.g (s+s) (PivotBits.budget C.g s u)

/-- This also covers both products before the final append multiplication. -/
def cap (s u : ℕ) := 3*(width C s u+s+C.g.loss+1)

variable {C}

theorem raise_table {M : Mat K n m} (ha : Table C.g M a) (hab : a ≤ b) :
    Table C.g M b := by
  obtain ⟨d,hd,hg,he⟩ := ha
  exact ⟨d,hd,C.g.mono hab hg,fun i j => C.g.mono hab (he i j)⟩

theorem matrix_height (hs : r ≤ s) (hy : Table C.g Y u)
    (ha : PivotBits.Local Y A) :
    Table C.g A (PivotBits.budget C.g s u) := by
  have ht := ha.bound hy
  rw [Fintype.card_fin] at ht
  exact raise_table ht (Nat.mul_le_mul hs (Nat.add_le_add_left hs _))

theorem local_height (hs : r ≤ s) (hy : Table C.g Y u)
    (ha : PivotBits.Local Y A) : Table C.g A (width C s u) :=
  raise_table (matrix_height hs hy ha) (Nat.le_add_right ..)

theorem partial_height (hs : r ≤ s) (hy : Table C.g Y u)
    (ha : PivotBits.Local Y A) (hn : n ≤ s) (hb : Sequential A B) :
    Table C.g B (width C s u) := by
  have h₂ := Nat.add_le_add hn hn
  apply raise_table (hb.bound (matrix_height hs hy ha))
  exact (Nat.mul_le_mul h₂ (Nat.add_le_add_left h₂ _)).trans (Nat.le_add_left ..)

theorem product_height (ha : Table C.g A a) (hb : Table C.g B b) :
    Table C.g (A*B) (a+b+C.g.loss+n) := by
  have hh := PivotBits.product ha hb
  rw [Fintype.card_fin] at hh
  exact hh

theorem complement (ha : Table C.g A a) : Table C.g (1-A) (a+1) := by
  obtain ⟨d,hd,hb,h⟩ := ha
  refine ⟨d,hd,C.g.mono (Nat.le_succ _) hb,?_⟩
  intro i j
  rw [Matrix.sub_apply,mul_sub,sub_eq_add_neg]
  apply C.g.plus _ (C.g.neg (h i j))
  rw [Matrix.one_apply]
  split
  · rw [mul_one]; exact hb
  · rw [mul_zero]; exact C.g.zero _

variable (C)

def Products (P : MM.Product K n n n t) (s u k : ℕ) : Prop :=
  ∀ A B : Sq K n, Table C.g A (cap C s u) → Table C.g B (cap C s u) →
    Runs C k (tree P.program) (.prod (C.matrix A) (C.matrix B)) (C.matrix (A*B))

variable {C}

theorem Products.run {P : MM.Product K n n n t} (h : Products C P s u k)
    (ha : Table C.g A a) (hb : Table C.g B b)
    (h₁ : a ≤ cap C s u) (h₂ : b ≤ cap C s u) :
    Runs C k (tree P.program) (.prod (C.matrix A) (C.matrix B)) (C.matrix (A*B)) :=
  h _ _ (raise_table ha h₁) (raise_table hb h₂)

structure Certified (C : Machine K) (E : Engine K n t) (s u k : ℕ) : Prop where
  sweeps : ScalarSweeps E
  runs : ∀ {r} {Y : Sq K r} {A : Sq K n}, r ≤ s → Table C.g Y u →
    PivotBits.Local Y A → Runs C k (tree E.code.program) (C.matrix A) (C.matrix (E.inv A))

theorem certified_small (hk : width C s u ≤ k) :
    Certified C (small (K:=K)) s u k := by
  refine ⟨Sequential.one,?_⟩
  intro r Y A hs hy ha
  exact singleton C A (raise_table (local_height hs hy ha) hk)

theorem residual {P : MM.Product K n n n t} (hp : Products C P s u k)
    (hn : n ≤ s) (ha : Table C.g A (width C s u))
    (hb : Table C.g B (width C s u)) :
    Runs C k (tree (residualCode P).program) (.prod (C.matrix A) (C.matrix B))
      (C.matrix (res A B)) := by
  have hc : width C s u ≤ cap C s u := by unfold cap; omega
  have h₁ := hp.run hb ha hc hc
  have h₂ := hp.run ha (product_height hb ha) hc (by unfold cap; omega)
  have f := left C (k:=k) (C.matrix A) (C.matrix B)
  have g := right C (k:=k) (C.matrix A) (C.matrix B)
  exact (f.pair ((f.pair ((g.pair f).seq h₁)).seq h₂)).seq (sub C _ _)

end WLMI.ThreadBits.Inverse
end
