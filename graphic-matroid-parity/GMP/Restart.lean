import GMP.Distance
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Closed cuts and the restart count

A residual exchange has a nonsingular bipartite matrix. Paired rows and
columns form records, except for the starting rows. The first unused stage of
a cut is a single distinguished position. Mate edges and dedicated entrances
force each occurrence of that cut back to that position.

The proof separates the finite determinant argument from the application
conditions. In particular, stopping has to exclude all unblocked regular
single exchanges. A failed scan alone is insufficient evidence.
-/

namespace GMP.Restart

open UMP.Augment Equiv Finset

section Matrix

variable {α C F : Type*} [Field F]

/-- A position belongs to the row side or the column side. -/
abbrev Position (α : Type*) := α ⊕ α

/-- The same permutation identifies the column side for every piece. -/
def index (σ : Perm α) : Position α → α := Sum.elim id σ

/-- Mate closure and the forced predecessor at a dedicated entrance. -/
inductive Forces (a b : Perm α) (M : Matrix α α F) : Position α → Position α → Prop where
  | mateRow (i : α) : Forces a b M (.inl i) (.inl (a i))
  | mateColumn (j : α) : Forces a b M (.inr j) (.inr (b j))
  | row {i j : α} (only : ∀ k, M i k ≠ 0 → k = j) :
      Forces a b M (.inl i) (.inr j)
  | column {i j : α} (only : ∀ k, M k j ≠ 0 → k = i) :
      Forces a b M (.inr j) (.inl i)

variable [DecidableEq α] {a b σ : Perm α} {M : Matrix α α F} {S : Finset α}
variable {x y : Position α}

/-- A nonsingular subminor cannot have a zero row or a zero column. -/
theorem forced_mem (hp : Piece a b M σ S) (hx : index σ x ∈ S)
    (h : Forces a b M x y) : index σ y ∈ S := by
  cases h with
  | mateRow i =>
    exact (hp.1 i).mpr hx
  | mateColumn j =>
    change σ j ∈ S at hx
    change σ (b j) ∈ S
    have hm := (hp.2.1 (σ j)).mpr hx
    simpa only [carry, Perm.mul_apply, inv_app] using hm
  | @row i j only =>
    change i ∈ S at hx
    change σ j ∈ S
    by_contra hn
    apply hp.2.2.2
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨i, hx⟩
    intro k
    change M i (σ⁻¹ k.val) = 0
    by_contra hne
    apply hn
    rw [← only _ hne, app_inv]
    exact k.property
  | @column i j only =>
    change σ j ∈ S at hx
    change i ∈ S
    by_contra hn
    apply hp.2.2.2
    apply Matrix.det_eq_zero_of_column_eq_zero ⟨σ j, hx⟩
    intro k
    change M k.val (σ⁻¹ (σ j)) = 0
    rw [inv_app]
    by_contra hne
    apply hn
    rw [← only _ hne]
    exact k.property

theorem forced_path_mem (hp : Piece a b M σ S) (hx : index σ x ∈ S)
    (h : Relation.ReflTransGen (Forces a b M) x y) : index σ y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ step ih => exact forced_mem hp ih step

variable [Fintype α]

/-- The hypotheses checked for a residual matrix and the closed cuts of one table.
`occurs c x` means that position `x` is a new stage position of cut `c`. -/
structure Blocked (a b : Perm α) (M : Matrix α α F) (closed : Finset C)
    (front : C → Position α) (occurs : C → Position α → Prop) : Prop where
  row_mate : Function.Involutive a
  col_mate : Function.Involutive b
  col_free : ∀ j, b j ≠ j
  regular : M.det ≠ 0
  predecessor : ∀ c ∈ closed, ∀ x, occurs c x →
    Relation.ReflTransGen (Forces a b M) x (front c)
  stopped : ∀ σ S, Piece a b M σ S →
    ∃ c ∈ closed, ∃ x, occurs c x ∧ index σ x ∈ S

variable {closed : Finset C} {front : C → Position α} {occurs : C → Position α → Prop}
variable {i v ℓ : ℕ}

/-- Each regular piece needs a different closed cut. Subdivision uses a
nonsingular minor for every piece, so there is no inference from one
nonzero matching term to nonzero determinant. -/
theorem Blocked.count (h : Blocked a b M closed front occurs)
    (hs : (singles a).card = 2 * v) : v ≤ closed.card := by
  classical
  obtain ⟨τ, P, hp, hd, _, hcount, _⟩ :=
    subdivision h.row_mate h.col_mate h.col_free h.regular
  rw [hs] at hcount
  have hpick (s : ↥P) : ∃ c : ↥closed, index τ (front c.val) ∈ s.val := by
    have hpiece := hp s.val s.property
    obtain ⟨c, hc, p, ho, hm⟩ := h.stopped _ _ hpiece
    exact ⟨⟨c, hc⟩, forced_path_mem hpiece hm (h.predecessor _ hc _ ho)⟩
  choose pick hmem using hpick
  have hinj : Function.Injective pick := by
    intro s t he
    by_contra hst
    have ht := hmem t
    rw [← he] at ht
    have hd' : Disjoint s.val t.val :=
      hd s.property t.property (fun h => hst (Subtype.ext h))
    exact disjoint_left.mp hd' (hmem s) ht
  have hle := Fintype.card_le_of_injective pick hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hle
  omega

/-- In the S rule, charge the cut to a record of the successful exchange
that first used it. This gives (S5) of the supplied draft. -/
theorem Blocked.S5 (h : Blocked a b M closed front occurs)
    (hs : (singles a).card = 2 * v)
    (charge : ↥closed → Fin i × Fin ℓ) (hinj : Function.Injective charge) :
    v ≤ i * ℓ := by
  have hle := Fintype.card_le_of_injective charge hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  exact (h.count hs).trans hle

/-- In the T rule, a closed cut uses a central record. There is one such
record per success. This gives (T0) of the supplied draft. -/
theorem Blocked.T0 (h : Blocked a b M closed front occurs)
    (hs : (singles a).card = 2 * v)
    (charge : ↥closed → Fin i) (hinj : Function.Injective charge) :
    v ≤ i := by
  have hle := Fintype.card_le_of_injective charge hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hle
  exact (h.count hs).trans hle

end Matrix


/-- The outcome of one table at one fixed odd distance. -/
structure Entry where
  wins : ℕ
  full : Bool
  deriving DecidableEq, Repr

def total : List Entry → ℕ
  | [] => 0
  | x :: xs => x.wins + total xs

def under : List Entry → ℕ
  | [] => 0
  | x :: xs => if x.full then under xs else under xs + 1

def filled : List Entry → ℕ
  | [] => 0
  | x :: xs => if x.full then filled xs + 1 else filled xs

/-- `K = ℓ` for S and `K = 1` for T. The last table is allowed to be empty.
A filled table may occur between any two underfilled ones. -/
inductive Schedule (K cap : ℕ) : List Entry → Prop where
  | nil : Schedule K cap []
  | cons {x : Entry} {xs : List Entry}
      (progress : xs ≠ [] → 0 < x.wins)
      (reached : x.full = true → cap ≤ x.wins)
      (shrink : x.full = false → total xs ≤ x.wins * K)
      (tail : Schedule K cap xs) : Schedule K cap (x :: xs)

variable {K cap : ℕ} {xs : List Entry}

theorem length_eq (xs : List Entry) : xs.length = filled xs + under xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.full <;> simp only [List.length_cons, filled, under, hx, Bool.false_eq_true,
      ite_false, ite_true] <;> omega

theorem Schedule.full_le (h : Schedule K cap xs) : filled xs * cap ≤ total xs := by
  induction h with
  | nil => simp [filled, total]
  | @cons x xs _ reached _ _ ih =>
    rw [filled, total]
    split
    · next hfull =>
      rw [Nat.succ_mul]
      have := reached hfull
      omega
    · omega

theorem Schedule.positive (h : Schedule K cap xs) (hu : 2 ≤ under xs) : 0 < total xs := by
  have hlen := length_eq xs
  cases h with
  | nil => simp [under] at hu
  | @cons x xs progress _ _ _ =>
    have hp := progress (by intro he; subst xs; simp at hlen; omega)
    rw [total]
    omega

/-- Exact integer version of the geometric decay argument. Two terminal
entries are harmless even when the final check reports no success. -/
theorem Schedule.growth (h : Schedule K cap xs) :
    (K+1)^(under xs - 2) ≤ K^(under xs - 2) * max 1 (total xs) := by
  induction h with
  | nil => simp [under, total]
  | @cons x xs _ _ shrink tail ih =>
    rw [under, total]
    split
    · exact ih.trans (Nat.mul_le_mul_left _ (max_le_max_left _ (Nat.le_add_left _ _)))
    · next hnot =>
      by_cases hu : 2 ≤ under xs
      · have ht := tail.positive hu
        have hsh := shrink (Bool.eq_false_iff.mpr hnot)
        rw [max_eq_right ht] at ih
        rw [max_eq_right (by omega : 1 ≤ x.wins + total xs),
          show under xs + 1 - 2 = under xs - 2 + 1 by omega, pow_succ, pow_succ]
        have hm : total xs * (K+1) ≤ K * (x.wins + total xs) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm K x.wins,
            Nat.mul_comm K (total xs)]
          omega
        calc
          _ ≤ (K^(under xs - 2) * total xs) * (K+1) := Nat.mul_le_mul_right _ ih
          _ = K^(under xs - 2) * (total xs * (K+1)) := mul_assoc _ _ _
          _ ≤ K^(under xs - 2) * (K * (x.wins + total xs)) := Nat.mul_le_mul_left _ hm
          _ = _ := (mul_assoc _ _ _).symm
      · rw [show under xs + 1 - 2 = 0 by omega, pow_zero, pow_zero, one_mul]
        exact le_max_left _ _

/-- Integer Bernoulli inequality, without division. -/
private theorem bernoulli (K d : ℕ) : (K+d) * K^d ≤ K * (K+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (K+d) * K^d * (K+1) := by
        rw [pow_succ]
        calc
          _ ≤ (K+d.succ) * (K^d * K) + d * K^d := Nat.le_add_right _ _
          _ = _ := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ K * (K+1)^d * (K+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

private theorem double_block (hk : 0 < K) : 2 * K^K ≤ (K+1)^K := by
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = (K+K) * K^K := by ring
    _ ≤ _ := bernoulli K K

private theorem double_groups (hk : 0 < K) (p : ℕ) :
    2^(p/K) * K^p ≤ (K+1)^p := by
  let q := p/K
  let r := p%K
  have he : p = K*q+r := (Nat.div_add_mod p K).symm
  change 2^q * K^p ≤ (K+1)^p
  conv_lhs => rhs; rw [he, pow_add, pow_mul]
  conv_rhs => rw [he, pow_add, pow_mul]
  rw [← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (double_block hk) q)
    (Nat.pow_le_pow_left (Nat.le_succ _) r)

/-- A bound uniform in the number and placement of filled tables. -/
theorem Schedule.under_le (h : Schedule K cap xs) (hk : 0 < K) :
    under xs ≤ K * (1 + Nat.log 2 (max 1 (total xs))) + 2 := by
  have hmul := (double_groups hk (under xs - 2)).trans h.growth
  rw [mul_comm (K^(under xs - 2))] at hmul
  have hpow := Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hk)
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  have hlt := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le hlog)
  rw [Nat.succ_eq_add_one] at hlt
  rw [Nat.mul_comm K _, Nat.add_comm 1 _]
  omega

theorem Schedule.tables_le (h : Schedule K cap xs) (hk : 0 < K) (hc : 0 < cap) :
    xs.length ≤ total xs / cap + K * (1 + Nat.log 2 (max 1 (total xs))) + 2 := by
  have hfull := (Nat.le_div_iff_mul_le hc).mpr h.full_le
  have hund := h.under_le hk
  rw [length_eq]
  omega

end GMP.Restart
