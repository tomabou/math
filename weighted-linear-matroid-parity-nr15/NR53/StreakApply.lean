import NR53.ReplaceNode

/-! P.15.3. Consecutive positive lengths give disjoint half-open windows. Closed endpoints permit two adjacent records. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace.Streak
open Matrix Finset Skew Wedge Wedge.Spin
variable {F I : Type} [Field F] {b k s r : ℕ} {t : ℕ → ℤ} {u : ℤ}

section

structure Clock (t : ℕ → ℤ) (b : ℕ) : Prop where
  initial : t 0 = 0
  step : ∀ k ≤ b, t k < t (k+1)

def Slot (t : ℕ → ℤ) (u : ℤ) (k : ℕ) := t k ≤ u ∧ u < t (k+1)

namespace Clock
variable (c : Clock t b)
include c

theorem mono (h : k ≤ s) (l : s ≤ b+1) : t k ≤ t s := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (c.step _ (by omega)).le

theorem strict (h : k < s) (l : s ≤ b+1) : t k < t s :=
  lt_of_lt_of_le (c.step k (by omega)) (c.mono h l)

theorem bounds (m : k ≤ b) (v : Slot t u k) : 0 ≤ u ∧ u < t (b+1) :=
  ⟨c.initial.symm.trans_le ((c.mono (Nat.zero_le k) (by omega)).trans v.1),
    v.2.trans_le (c.mono (by omega) le_rfl)⟩

end Clock

end

/-! A run of shears with a fixed pivot has a one-column representative for each prefix, including cancellation at the upper boundary. -/
section
variable [DecidableEq I] {a i : I} {v : ℕ → I → F}

section

def merge (a : I) (v : ℕ → I → F) (k : ℕ) (i : I) :=
  axis F i a + ∑ j ∈ range k, offset a (v j) i

theorem displacement (a : I) (v : ℕ → I → F) (k : ℕ) (i : I) :
    offset a (merge a v k) i = ∑ j ∈ range k, offset a (v j) i := by
  simp [offset,merge]

theorem intact (h : ∀ j < k, v j a = 1) : merge a v k a = 1 := by
  have g : ∑ j ∈ range k, offset a (v j) a = 0 :=
    sum_eq_zero (fun j l => by simp [offset,h j (mem_range.mp l),axis])
  simp [merge,g,axis]

variable [Fintype I]

end

/-! P.15.4. The uncut upper column determines every prefix, including components that entered inside the segment. -/
section
variable {d : I → ℤ} {y : I → F}

section

structure Seen (t : ℕ → ℤ) (b : ℕ) (d : I → ℤ) (a : I) (v : ℕ → I → F) (y : I → F) : Prop where
  clock : Clock t b
  base : d a = 0
  unit : ∀ k ≤ b, v k a = 1
  live : y a ≠ 0
  slot : ∀ k ≤ b, ∀ i, i ≠ a → v k i ≠ 0 → Slot t (d i) k
  reads : ∀ i, d i < t (b+1) → y i / y a = merge a v (b+1) i

namespace Seen
variable (h : Seen t b d a v y)
include h

theorem active (m : k ≤ b) (l : offset a (v k) i ≠ 0) : Slot t (d i) k := by
  by_cases e : i=a
  · subst i; simp [offset,h.unit k m,axis] at l
  exact h.slot k m i e (by simpa [offset,axis,Ne.symm e] using l)

theorem partial_sum (m : k ≤ b+1) (e : i ≠ a) :
    merge a v k i = if 0 ≤ d i ∧ d i < t k then y i / y a else 0 := by
  split
  next l =>
    rw [h.reads i (l.2.trans_le (h.clock.mono m le_rfl)),merge,merge]
    congr 1
    apply sum_subset (range_mono m)
    intro j z l'
    rw [mem_range] at z l'
    by_contra g
    have a := h.active (k:=j) (by omega) g
    exact l.2.not_ge ((h.clock.mono (by omega) (by omega)).trans a.1)
  next l =>
    have q : ∑ j ∈ range k, offset a (v j) i = 0 := by
      apply sum_eq_zero
      intro j g
      rw [mem_range] at g
      by_contra n
      have z := h.active (k:=j) (by omega) n
      exact l ⟨(h.clock.bounds (by omega) z).1,z.2.trans_le (h.clock.mono g m)⟩
    simp [merge,q,axis,Ne.symm e]

theorem part (m : k ≤ b) (e : i ≠ a) :
    v k i = if t k ≤ d i ∧ d i < t (k+1) then y i / y a else 0 := by
  split
  next p =>
    have w : Slot t (d i) k := p
    have r := h.partial_sum (k:=k+1) (by omega) e
    rw [ite_eq_left ⟨(h.clock.bounds m w).1,w.2⟩] at r
    have g := h.partial_sum (k:=k) (by omega) e
    rw [ite_eq_right (fun z => w.1.not_gt z.2)] at g
    rw [← r,merge,sum_range_succ,← add_assoc,← merge,g,zero_add]
    simp [offset,axis,Ne.symm e]
  next p => exact by_contra (fun l => p (h.slot k m i e l))

end Seen

end

/-! One existing Replace directive encodes the entire positive-length interval by its endpoint and the adjusted gaps at entry. -/
section
variable {M : ℕ → (I → F) ≃ₗ[F] (I → F)} {p q σ τ : ℕ → I → ℤ} {j : ℕ → I}
  {l : ℕ → ℤ}
variable [Fintype I]
variable {n N : ℕ} {e : I ≃ Fin N} {c : Directive} {x : Mem F}

section

structure Labels (e : I ≃ Fin N) (c : Directive) (d : I → ℤ) (t : ℕ → ℤ) (b : ℕ) : Prop where
  price : ∀ i, c.2.1 (e i).val - c.2.2.1 = d i
  stop : 2*c.2.2.2.1 = t (b+1)

omit [Fintype I] in
theorem Labels.column (g : Labels e c d t b) (h : Seen t b d a v (read e x)) (i : I) :
    ratio c x (e a).val (e i).val = merge a v (b+1) i := by
  have r : c.2.1 (e a).val = c.2.2.1 := sub_eq_zero.mp ((g.price a).trans h.base)
  have l : 0 < t (b+1) := h.clock.initial.symm.trans_lt (h.clock.strict (by omega) le_rfl)
  simp only [ratio,window,r,g.price,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not,not_le,Nat.cast_ofNat,g.stop]
  by_cases w : i = a
  · subst i
    have m : x (e a).val ≠ 0 := h.live
    rw [h.base,ite_eq_left ⟨le_rfl,l⟩,div_self m,intact (fun k u => h.unit k (by omega))]
  · exact (h.partial_sum le_rfl w).symm

variable [DecidableEq F]

omit [Fintype I] [DecidableEq I] in
theorem Labels.eligible_iff (g : Labels e c d t b) (i : I) :
    eligible c x (e i).val = true ↔ d i = 0 ∧ read e x i ≠ 0 := by
  simp [eligible,read,← g.price,sub_eq_zero]

end

/-! A whole streak uses one actual update of the adaptive replacement program. The selected pivot, inverse and all intermediate normalized columns refer to this same execution. -/
section
variable [DecidableEq F] {m : Mem Directive} {V : Grid F} {w : Report F}
  {L : (I → F) ≃ₗ[F] (I → F)}

def usable (d : I → ℤ) (y : I → F) (i : I) := d i = 0 ∧ y i ≠ 0

end

end

end

end

end NR53.Replace.Streak
