import Rank2.Large.Screen

/-! Accounting for a single handled root and for a sequence of such
roots. The counter is the total number of pivots since initialization.
The size discrepancy is an exact identity, not an amortized estimate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Cache
variable {I E K : Type} [Field K] [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]
  {n N d s t c c' c'' u v : ℕ} {D D' D'' S : Finset E}
  {o o' o'' : Owner n I E} {l : E → ℕ} {p : Slot n I → ℕ}

abbrev State (n : ℕ) (I E : Type) := Finset E × Owner n I E × ℕ

def size (o : Owner n I E) := Rank2.Large.total (sets o)

def rootCost (N : ℕ) := 24*N+10+N*(digits N*3+3)
def pathCost (s J N : ℕ) := visitCost J (readCost s) + turnCost s N + 3
def effort (D : Finset E) (c : ℕ) := 2*D.card + c
def invoice (s J N t u : ℕ) (D D' : Finset E) (c c' : ℕ) :=
  u * rootCost N + (effort D' c' - effort D c) * pathCost s J N + bill s N t c c'

structure Advance (l : E → ℕ) (p : Slot n I → ℕ) (d : ℕ) (D : Finset E)
    (o : Owner n I E) (c : ℕ) (D' : Finset E) (o' : Owner n I E) (c' : ℕ) : Prop where
  more : D ⊆ D'
  inc : c ≤ c'
  held : ∀ z, Held o z → Held o' z
  grow : size o ≤ size o'
  steps : c' + d * size o = c + d * size o'
  frozen : c' + (fixed l p d o).card = c + (fixed l p d o').card

omit [DecidableEq I] in
theorem Advance.nil (h : D ⊆ D') :
    Advance l p d D o c D' o c :=
  ⟨h,le_rfl,fun _ h => h,le_rfl,rfl,rfl⟩

omit [DecidableEq I] in
theorem Advance.trans (h₁ : Advance l p d D o c D' o' c')
    (h₂ : Advance l p d D' o' c' D'' o'' c'') :
    Advance l p d D o c D'' o'' c'' :=
  ⟨h₁.more.trans h₂.more,h₁.inc.trans h₂.inc,fun z => (h₂.held z) ∘ (h₁.held z),
    h₁.grow.trans h₂.grow,by have := h₁.steps; have := h₂.steps; omega,
    by have := h₁.frozen; have := h₂.frozen; omega⟩

omit [DecidableEq I] in
theorem Advance.invoice_add (h₁ : Advance l p d D o c D' o' c')
    (h₂ : Advance l p d D' o' c' D'' o'' c'') (s J N t u v : ℕ) :
    invoice s J N t u D D' c c' + invoice s J N t v D' D'' c' c'' =
    invoice s J N t (u+v) D D'' c c'' := by
  have h₃ : effort D' c' - effort D c + (effort D'' c'' - effort D' c') =
      effort D'' c'' - effort D c := by
    unfold effort
    have := card_le_card h₁.more; have := card_le_card h₂.more
    have := h₁.inc; have := h₂.inc
    omega
  have h₄ := congrArg (· * pathCost s J N) h₃
  simp only [Nat.add_mul] at h₄
  have := bill_join h₁.inc h₂.inc s N t
  unfold invoice
  rw [Nat.add_mul]
  omega

omit [DecidableEq I] in
theorem Advance.invoice_le (h : Advance l p d D o c D' o' c')
    (s N t u : ℕ) (he : Fintype.card E ≤ N) (hj : Fintype.card (Slot n I) ≤ N) :
    invoice s (footprint n I E) N t u D D' c c' ≤
      u * rootCost N + 3*N * pathCost s N N + bill s N t c c' := by
  have hm := h.frozen
  have hh := (card_le_univ (fixed l p d o')).trans hj
  have hx := (card_le_univ D').trans he
  unfold invoice
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul ?_ ?_) _) _
  · unfold effort; omega
  · unfold pathCost visitCost probeCost
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (max_le hj he)) _) _) _

theorem gain_step {A : Matrix I E K} {X : Matrix (Slot n I) E K}
    {x : E} {r : Route n I E}
    (hp : Phase A S l d p D' o X) (hx : l x = 0) (hu : ¬Held o x)
    (hr : Trail l p D' o X x r) (hg : Gains A S l d p D' o X x r)
    (h : D ⊆ D') (c : ℕ) :
    Advance l p d D o c D' (place o r) (c+r.length) := by
  have hs : size (place o r) = size o + 1 := hg.size hp hu
  have hd := hr.distance hp
  refine ⟨h,Nat.le_add_right ..,fun z hz => (hg.held z).mpr (Or.inr hz),by omega,?_,?_⟩
  · rw [hs,Nat.mul_add,Nat.mul_one]; omega
  · rw [hg.fixed_eq]; omega

omit [DecidableEq E] [Fintype E] in
theorem invoice_none (hD : D ⊆ D') (s J N t c : ℕ) (n : ℕ) (I : Type) :
    21*N+10 + visits D D' (none : Option (Route n I E)) * visitCost J (readCost s) ≤
      invoice s J N t 1 D D' c c := by
  have := card_le_card hD
  unfold invoice rootCost pathCost
  rw [one_mul]
  refine (Nat.add_le_add (show 21*N+10 ≤ 24*N+10+N*(digits N*3+3) by omega)
    (Nat.mul_le_mul ?_ (by omega : visitCost J (readCost s) ≤ _))).trans
      (Nat.le_add_right ..)
  simp only [visits,effort]
  omega

omit [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E] in
theorem invoice_some (hD : D ⊆ D') (s J N t c : ℕ) (r : Route n I E) :
    21*N+10 + (visits D D' (some r) * visitCost J (readCost s) +
      (3*N + r.length * 3 + N*(digits N*3+3) + (r.length * turnCost s N + bill s N t c (c+r.length)))) ≤
      invoice s J N t 1 D D' c (c+r.length) := by
  have := card_le_card hD
  have hv : visits D D' (some r) = effort D' (c+r.length) - effort D c := by
    simp only [visits,effort]; omega
  have hl : r.length ≤ visits D D' (some r) := by simp only [visits]; omega
  have hh := Nat.mul_le_mul_right (turnCost s N) hl
  unfold invoice pathCost rootCost
  rw [one_mul,← hv]
  simp only [Nat.mul_add]
  omega

end Rank2.Large.Paint
