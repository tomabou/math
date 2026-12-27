import WSEraseGrid
import WSCertScore

/-!
# Instrumentation erasure for observation scores

The fixed formula tree and the number of nested loops can affect program
syntax. Induction on these parameters shows that bounds used during their
verification have no influence on the emitted instructions.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
open scoped Classical

variable {F X : Type} [Field F] [Carrier F X] {h h' : Height F}
  {P P' : X → Prop} {d k n H H' r r' b b' a a' : ℕ}

theorem erase_formula {D : X → Data d k F} (e : Formula d k)
    (read : ∀ i, With h P (fun x => D x i) r)
    (small : ∀ x, P x → ∀ i, h.ht (D x i) ≤ H)
    (read' : ∀ i, With h' P' (fun x => D x i) r')
    (small' : ∀ x, P' x → ∀ i, h'.ht (D x i) ≤ H')
    (eq : ∀ i, plain a (read i) = plain a' (read' i)) :
    plain a (letI := h; e.cert (D := D) read small) =
    plain a' (letI := h'; e.cert (D := D) read' small') := by
  induction e with
  | zero | one => rfl
  | coord i => exact eq i
  | neg u hu => exact Erase.seq hu rfl
  | add u v hu hv | mul u v hu hv => exact Erase.two hu hv

theorem erase_allList {α : Type} (p : X → α → Prop)
    (u : ∀ i, With h P (fun x => decide (p x i)) b)
    (u' : ∀ i, With h' P' (fun x => decide (p x i)) b')
    (eq : ∀ i, plain a (u i) = plain a' (u' i)) (l : List α) :
    plain a (letI := h; certAllList p u l) =
    plain a' (letI := h'; certAllList p u' l) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact Erase.branch (eq i) ih rfl

theorem erase_strict {f : X → Fin k → Fin n}
    (u : ∀ i, With h P (fun x => f x i) r)
    (u' : ∀ i, With h' P' (fun x => f x i) r')
    (eq : ∀ i, plain a (u i) = plain a' (u' i)) :
    plain a (letI := h; certStrict (f := f) u) =
    plain a' (letI := h'; certStrict (f := f) u') := by
  apply erase_allList
  intro i
  apply erase_allList
  intro j
  by_cases lt : i < j
  · simp only [lt,↓reduceDIte]
    exact Erase.two (Erase.seq (eq i) rfl) (Erase.seq (eq j) rfl)
  · simp only [lt,↓reduceDIte]
    rfl

omit [Field F] [Carrier F X] in
lemma Erase.sumN {ι : Type} [Index ι] {u u' : Code F (X × ι) ℕ}
    (hu : u = u') :
    Code.fold (.literal 0) u (.num .plus) = Code.fold (.literal 0) u' (.num .plus) :=
  by rw [hu]

/-- Invariance of a loop body is required only on states and coordinates
whose accessors already have identical syntax. -/
theorem erase_tuples {t : X → (Fin k → Fin n) → ℕ} {c c' : ℕ → ℕ → ℕ}
    (u : letI := h; TupleBody F P t c) (u' : letI := h'; TupleBody F P' t c')
    (body : ∀ {Y : Type} [Carrier F Y] {Q Q' : Y → Prop} {v : Y → X}
      {b b' r r' : ℕ} (hv : With h Q v b) (ok : ∀ y, Q y → P (v y))
      (hv' : With h' Q' v b') (ok' : ∀ y, Q' y → P' (v y))
      (f : Y → Fin k → Fin n) (hf : ∀ i, With h Q (fun y => f y i) r)
      (hf' : ∀ i, With h' Q' (fun y => f y i) r'),
      plain a hv = plain a' hv' → (∀ i, plain a (hf i) = plain a' (hf' i)) →
      plain a (u hv ok f hf) = plain a' (u' hv' ok' f hf')) :
    plain a (letI := h; certTuples (t := t) (c := c) u) =
    plain a' (letI := h'; certTuples (t := t) (c := c') u') := by
  induction k generalizing X c c' with
  | zero =>
    exact body (Y := X) (v := fun x => x) (Q := P) (Q' := P') (r := 0) (r' := 0)
      (letI := h; Cert.id) (fun _ hx => hx) (letI := h'; Cert.id) (fun _ hx => hx)
      (fun _ => Fin.elim0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) rfl (fun i => Fin.elim0 i)
  | succ k ih =>
    apply Erase.sumN (ι := Fin n)
    apply ih (X := X × Fin n)
    intro Y _ Q Q' v b b' r r' hv ok hv' ok' f hf hf' eqv eqf
    apply body (Y := Y)
    · exact Erase.seq eqv rfl
    · intro i
      cases i using Fin.cases with
      | zero => exact Erase.seq eqv rfl
      | succ j => exact eqf j

theorem erase_nonzero {D : X → Data d n F} (t : Test d)
    (u : With h P D b) (small : ∀ x, P x → ∀ i, h.ht (D x i) ≤ H)
    (u' : With h' P' D b') (small' : ∀ x, P' x → ∀ i, h'.ht (D x i) ≤ H')
    (f : X → Fin t.arity → Fin n)
    (hf : ∀ i, With h P (fun x => f x i) r)
    (hf' : ∀ i, With h' P' (fun x => f x i) r')
    (eu : plain a u = plain a' u') (ef : ∀ i, plain a (hf i) = plain a' (hf' i)) :
    plain a (letI := h; certNonzero t u small f hf) =
    plain a' (letI := h'; certNonzero t u' small' f hf') := by
  apply Erase.branch
  · apply Erase.seq
    · apply erase_formula (X := X)
      intro i
      exact Erase.two eu (Erase.two (Erase.two (ef i.1.1) rfl) (Erase.two (ef i.2.1) rfl))
    · rfl
  · rfl
  · rfl

theorem erase_tally (h h' : Height F) (t : Test d) (n H H' a a' : ℕ) :
    plain a (letI := h; certTally (F := F) (n := n) (H := H) t) =
    plain a' (letI := h'; certTally (F := F) (n := n) (H := H') t) := by
  apply erase_tuples (X := Data d n F)
  intro Y _ Q Q' D b b' r r' hv ok hv' ok' f hf hf' eqv eqf
  apply Erase.branch
  · exact erase_strict (f := f) hf hf' eqf
  · exact erase_nonzero t hv ok hv' ok' f hf hf' eqv eqf
  · rfl

theorem erase_list (h h' : Height F) (l : List (Test d)) (n H H' a a' : ℕ) :
    plain a (letI := h; certList (F := F) (n := n) (H := H) l) =
    plain a' (letI := h'; certList (F := F) (n := n) (H := H') l) := by
  induction l with
  | nil => rfl
  | cons t l ih => exact Erase.two (erase_tally h h' t n H H' a a') ih

theorem erase_score (h h' : Height F) (s : Budget d) (n H H' a a' : ℕ) :
    plain a (letI := h; certScore (F := F) (n := n) s H) =
    plain a' (letI := h'; certScore (F := F) (n := n) s H') :=
  erase_list h h' s.2.toList n H H' a a'

end BoundedRank.WS
