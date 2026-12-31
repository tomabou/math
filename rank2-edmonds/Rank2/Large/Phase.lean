import Rank2.Large.Label

/-! A blocking phase freezes both vertex and slot labels. DFS marks
vertices dead on unsuccessful return. Its successful paths enter only
slots whose occupant still has the frozen label of that slot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint

open Finset
variable {E I K : Type} [Field K] [DecidableEq E] [DecidableEq I] [Fintype I]
  {n d : ℕ} {A : Matrix I E K} {o : Owner n I E}
  {X : Matrix (Slot n I) E K} {x y : E} {j k : Slot n I}
  {S D D' : Finset E} {l : E → ℕ} {p : Slot n I → ℕ}

/-- Admissible destination, excluding both dead and previously entered slots. -/
def Open (l : E → ℕ) (p : Slot n I → ℕ) (D : Finset E) (o : Owner n I E) (j : Slot n I) :=
  match o j with
  | none => True
  | some y => l y = p j ∧ y ∉ D

structure Edge (l : E → ℕ) (p : Slot n I → ℕ) (D : Finset E) (o : Owner n I E)
    (X : Matrix (Slot n I) E K) (x : E) (j : Slot n I) : Prop where
  tight : p j = l x + 1
  nz : X j x ≠ 0
  dest : Open l p D o j

structure Phase (A : Matrix I E K) (S : Finset E) (l : E → ℕ) (d : ℕ)
    (p : Slot n I → ℕ) (D : Finset E) (o : Owner n I E)
    (X : Matrix (Slot n I) E K) : Prop where
  coords : Coordinates A o X
  valid : Valid S o
  blank : ∀ j, o j = none → p j = d
  price_le : ∀ j, price o l d j ≤ p j
  admissible : ∀ j x, X j x ≠ 0 → p j ≤ l x + 1
  blocked : ∀ x ∈ D, ∀ j, ¬Edge l p D o X x j

omit [DecidableEq E] in
theorem Roots.phase (h : Roots A S o X l d) : Phase A S l d (price o l d) ∅ o X :=
  ⟨h.coords,h.valid,fun j hj => by simp [price,hj],fun _ => le_rfl,h.admissible,by simp⟩

omit [DecidableEq I] [Fintype I] [DecidableEq E] in
theorem Open.anti (h : Open l p D' o j) (hd : D ⊆ D') : Open l p D o j := by
  unfold Open at *
  cases he : o j <;> rw [he] at h
  · trivial
  · exact ⟨h.1,fun hy => h.2 (hd hy)⟩

omit [DecidableEq I] [Fintype I] [DecidableEq E] in
theorem Open.real (h : Open l p D o j) (he : o j = some y) :
    l y = p j ∧ y ∉ D := by simpa [Open,he] using h

theorem Phase.close (h : Phase A S l d p D o X)
    (hf : ∀ j, ¬Edge l p D o X x j) : Phase A S l d p (insert x D) o X := by
  refine ⟨h.coords,h.valid,h.blank,h.price_le,h.admissible,?_⟩
  intro z hz j he
  have he' : Edge l p D o X z j := { he with dest := he.dest.anti (subset_insert ..) }
  rcases mem_insert.mp hz with rfl|hz
  · exact hf _ he'
  · exact h.blocked _ hz _ he'

def raise (l : E → ℕ) (D : Finset E) (x : E) := if x ∈ D then l x else l x + 1

omit [DecidableEq I] [Fintype I] in
theorem next_le (ho : price o l d j ≤ p j) :
    price o (raise l D) (d+1) j ≤ p j + 1 ∧
    (¬ Open l p D o j → price o (raise l D) (d+1) j ≤ p j) := by
  unfold Open price at *
  cases he : o j <;> rw [he] at ho <;> simp only [raise] at *
  · simp [ho]
  · split <;> simp_all <;> omega

theorem Phase.advance (h : Phase A S l d p D o X)
    (hf : ∀ x ∈ S, ¬Held o x → l x = 0 ∧ x ∈ D) :
    Roots A S o X (raise l D) (d+1) := by
  refine ⟨h.coords,h.valid,?_,?_⟩
  · intro x hx hu
    obtain ⟨hz,hd⟩ := hf _ hx hu
    simp [raise,hz,hd]
  · intro j x hn
    have hu := h.admissible _ _ hn
    have he := next_le (D := D) (h.price_le j)
    unfold raise
    by_cases hd : x ∈ D
    · simp only [hd,↓reduceIte]
      by_cases ht : p j = l x + 1
      · exact (he.2 (fun hj => h.blocked x hd j ⟨ht,hn,hj⟩)).trans hu
      · exact he.1.trans (by omega)
    · simp only [hd,↓reduceIte]
      exact he.1.trans (Nat.succ_le_succ hu)

omit [DecidableEq E] in
theorem pivot_above (h : Phase A S l d p D o X) (ht : p j = l x + 1)
    (hk : p j < p k) (u : E) : pivot X j x k u = X k u := by
  have hn : k ≠ j := by rintro rfl; omega
  have hz : X k x = 0 := by by_contra he; have := h.admissible k x he; omega
  simp [pivot,Matrix.vecMulVec_apply,column,hn,hz]

omit [DecidableEq E] [Fintype I] in
theorem pivot_zero (hz : X k y = 0) (hj : X j y = 0) :
    pivot X j x k y = 0 := by
  simp [pivot, Matrix.vecMulVec_apply, Matrix.row_apply, hz,hj]

omit [DecidableEq E] [Fintype I] in
theorem Open.prev (hp : Open l p D (enter o j x) k) (ht : p j = l x + 1) :
    k ≠ j ∧ Open l p D o k := by
  by_cases e : k = j
  · subst k
    have := (hp.real (y := x) (by simp [enter])).1
    omega
  · exact ⟨e,by simpa [Open,enter,e] using hp⟩

omit [DecidableEq E] in
theorem Phase.install (h : Phase A S l d p D o X)
    (hs : x ∈ S) (hx : ¬Held o x) (e : Edge l p D o X x j) :
    Phase A S l d p D (enter o j x) (pivot X j x) := by
  refine ⟨h.coords.pivot e.nz,h.valid.enter hs hx j,?_,?_,?_,?_⟩
  · intro k hk
    by_cases he : k = j
    · simp [he,enter] at hk
    · exact h.blank _ (by simpa [enter,he] using hk)
  · intro k
    by_cases he : k = j
    · subst k
      simp [price,enter,e.tight]
    · simpa [price,enter,he] using h.price_le k
  · intro k u hn
    by_contra hl
    have hz : X k u = 0 := by by_contra hg; exact hl (h.admissible _ _ hg)
    by_cases ha : p j < p k
    · exact hn ((pivot_above h e.tight ha _).trans hz)
    · apply hn
      exact pivot_zero hz (by by_contra hg; have := h.admissible j u hg; omega)
  · intro u hu k hn
    obtain ⟨_,hp⟩ := hn.dest.prev e.tight
    have hz : X k u = 0 := by
      by_contra hg
      exact h.blocked u hu k ⟨hn.tight,hg,hp⟩
    have ht := hn.tight
    rcases lt_trichotomy (p j) (p k) with ha|ha|ha
    · exact hn.nz ((pivot_above h e.tight ha _).trans hz)
    · exact hn.nz (pivot_zero hz (by
        by_contra hg
        exact h.blocked u hu j ⟨ha.trans ht,hg,e.dest⟩))
    · exact hn.nz (pivot_zero hz (by by_contra hg; have := h.admissible j u hg; omega))

end Rank2.Large.Paint
