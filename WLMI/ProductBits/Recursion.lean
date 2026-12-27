import WLMI.ProductBits.Blocks
import WLMI.Height.Tables
import WLMI.Algebra.MatrixTheorem

/-!
# Fixed-shape products at every level of the recursion

The active input blocks are obtained by the two `MM.linearBlock`
expressions of `MM.joinProduct`. When decoding, the completed child
is the exact matrix product, even when its own evaluation used
additional recursive calls. Thus decoding never compounds a previous
estimate for a child's arithmetic.
-/
noncomputable section
namespace WLMI.ProductBits.Fixed
open WLMI.Height WLMI.PivotBits WLMI.MM Finset
variable {K : Type} [Field K] {a b c d m n k r v l s h t B u : ℕ}
    {F : Formula a b c d} {X : Tab K m k} {Y : Tab K k n}
    {A : Tab K r l} {D : Tab K l v} {x : K} {g : Gauge K} {S T : K → Prop}

def rate (_F : Formula a b c d) := 1+a+b+c

theorem encL (F : Formula a b c d) : weight F.P ≤ size F := by unfold size; omega
theorem encR (F : Formula a b c d) : weight F.Q ≤ size F := by unfold size; omega
theorem dec (F : Formula a b c d) : weight F.R ≤ size F := by unfold size; omega

/-- Descent into the selected multiplication subtask. -/
inductive Call (F : Formula a b c d) (X : Tab K m k) (Y : Tab K k n) :
    ℕ → ∀ {r v l : ℕ}, Tab K r l → Tab K l v → Prop
  | root : Call F X Y 0 X Y
  | child {p r v l : ℕ} {A : Tab K (a*r) (c*l)} {D : Tab K (c*l) (b*v)}
      (h : Call F X Y p A D) (j : Fin d) :
      Call F X Y (p+1) (linearBlock F.P A j) (linearBlock F.Q D j)

/-- Partial values at one call. Inner sums and elementary products are
included by allowing a singleton outer summation set. The literal case
also covers the intermediate values of the finite lookup. -/
inductive Node (F : Formula a b c d) :
    ∀ {m n k : ℕ}, Tab K m k → Tab K k n → K → Prop
  | literal {m n k : ℕ} {X : Tab K m k} {Y : Tab K k n} {x : K}
      (h : Literal (size F) x) : Node F X Y x
  | left {m n k : ℕ} {X : Tab K m k} {Y : Tab K k n} (i j) : Node F X Y (X i j)
  | right {m n k : ℕ} {X : Tab K m k} {Y : Tab K k n} (i j) : Node F X Y (Y i j)
  | dot {m n k : ℕ} {X : Tab K m k} {Y : Tab K k n} (i j) (I : Finset (Fin k)) :
      Node F X Y (∑ q ∈ I, X i q * Y q j)
  | first {m n k : ℕ} {X : Tab K (a*m) (c*k)} {Y : Tab K (c*k) (b*n)}
      (r i j I J) : Node F X Y (encoded F.P X r i j I J)
  | second {m n k : ℕ} {X : Tab K (a*m) (c*k)} {Y : Tab K (c*k) (b*n)}
      (r i j I J) : Node F X Y (encoded F.Q Y r i j I J)
  | result {m n k : ℕ} {X : Tab K (a*m) (c*k)} {Y : Tab K (c*k) (b*n)}
      (i j I) :
      Node F X Y (decoded F.R
        (fun r => MM.mul (linearBlock F.P X r) (linearBlock F.Q Y r)) i j I)

theorem Call.gates (hc : 0 < c) (h : Call F X Y t A D) :
    l ≤ k ∧
    (∀ i j, Gate (Cells (Matrix.of X)) (Literal (size F)) (t*rate F) (A i j)) ∧
    (∀ i j, Gate (Cells (Matrix.of Y)) (Literal (size F)) (t*rate F) (D i j)) := by
  induction h with
  | root =>
    rw [zero_mul]
    exact ⟨le_rfl,fun i j => .read ⟨i,j,rfl⟩,fun i j => .read ⟨i,j,rfl⟩⟩
  | child _ j ih =>
    obtain ⟨hl,hx,hy⟩ := ih
    rw [Nat.succ_mul]
    exact ⟨(Nat.le_mul_of_pos_left _ hc).trans hl,
      fun i q => (linear (encL F) hx j i q).mono (by unfold rate; omega),
      fun i q => (linear (encR F) hy j i q).mono (by unfold rate; omega)⟩

theorem Node.gates (hc : 0 < c) (h : Node F A D x) (hl : l ≤ k)
    (ha : ∀ i j, Gate S (Literal (size F)) t (A i j))
    (hd : ∀ i j, Gate T (Literal (size F)) t (D i j)) (ht : t+rate F ≤ s) :
    Signals S T (Literal (size F)) s (k+1+d) x := by
  unfold rate at ht
  cases h with
  | literal h => exact .inl (.inl ((Gate.param h).mono (by omega)))
  | left i j => exact .inl (.inl ((ha i j).mono (by omega)))
  | right i j => exact .inl (.inr ((hd i j).mono (by omega)))
  | dot i j I =>
    right
    exact (elementary (s:=s) (fun u v => (ha u v).mono (by omega))
      (fun u v => (hd u v).mono (by omega)) i j I).mono (by omega)
  | first r i j I J =>
    exact .inl (.inl ((encoding (encL F) ha r i j I J).mono (by omega)))
  | second r i j I J =>
    exact .inl (.inr ((encoding (encR F) hd r i j I J).mono (by omega)))
  | @result m n l X Y i j I =>
    right
    have h₁ (r : Fin d) (i j) : Gate S (Literal (size F)) s (linearBlock F.P X r i j) :=
      (linear (encL F) ha r i j).mono (by omega)
    have h₂ (r : Fin d) (i j) : Gate T (Literal (size F)) s (linearBlock F.Q Y r i j) :=
      (linear (encR F) hd r i j).mono (by omega)
    have h₃ (r : Fin d) (i j) := exact_product (h₁ r) (h₂ r) i j
    have h₄ : l ≤ k := (Nat.le_mul_of_pos_left _ hc).trans hl
    exact (decoding (dec F) h₃ i j I).mono (by omega)

/-- All calls of depth at most h, taken together. -/
def During (F : Formula a b c d) (h : ℕ) (X : Tab K m k) (Y : Tab K k n) (x : K) :=
  ∃ t ≤ h, ∃ r v l, ∃ A : Tab K r l, ∃ D : Tab K l v, Call F X Y t A D ∧ Node F A D x

theorem during (hc : 0 < c) (hx : Table g (Matrix.of X) u) (hy : Table g (Matrix.of Y) u)
    (h : ℕ) (F : Formula a b c d) :
    Joint g (During F h X Y) (bill g (size F) u ((h+1)*rate F) (k+1+d)) := by
  apply (signals_height ((joint_cells _).mpr hx) ((joint_cells _).mpr hy)
    (pool g (size F)) ((h+1)*rate F) (k+1+d)).sub
  rintro x ⟨t,ht,r,v,l,A,D,hcall,hnode⟩
  obtain ⟨hl,ha,hd⟩ := hcall.gates hc
  apply hnode.gates hc hl ha hd
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _

theorem padded (F : Family a b c s) (h : ℕ)
    (hx : Table g (Matrix.of X) u) (hy : Table g (Matrix.of Y) u) :
    Joint g (During F.rule h
      (MM.resize ((F.base^a)^h) ((F.base^c)^h) X)
      (MM.resize ((F.base^c)^h) ((F.base^b)^h) Y))
      (bill g (size F.rule) u ((h+1)*rate F.rule) ((F.base^c)^h+1+F.terms)) := by
  have hbase : 0 < F.base := by have := F.large; omega
  exact during (pow_pos hbase c) (hx.resize _ _) (hy.resize _ _) h F.rule

end WLMI.ProductBits.Fixed
