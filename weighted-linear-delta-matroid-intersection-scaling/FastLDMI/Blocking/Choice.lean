import FastLDMI.Blocking.Equation

/-!
A right fold keeps an actual sublist of the supplied records. An
absent equation represents a zero vector, including on empty axes.
The payload is never used as a predicate or compared.
-/

namespace FastLDMI.Blocking.Sparse
open LDMI

variable {E X K : Type} [Field K]

abbrev Encode (E X K : Type) := E → Option (Equation X K)

def form (q : Encode E X K) : Form E X K := fun e z =>
  match q e with
  | some p => eval p z
  | none => 0

theorem form_linear (q : Encode E X K) : Linear (form q) where
  add e x y := by
    cases h : q e with
    | none => simp [form,h]
    | some p => simpa [form,h] using eval_linear.add p x y
  smul e a x := by
    cases h : q e with
    | none => simp [form,h]
    | some p => simpa [form,h] using eval_linear.smul p a x

variable [DecidableEq X] [DecidableEq K]
abbrev Batch (E X K : Type) := Store X K × List E

def request (N : ℕ) (q : Encode E X K) (e : E) (T : Store X K) :=
  match q e with
  | none => none
  | some p => offer N T p

def receive (N : ℕ) (q : Encode E X K) (e : E) (a : Batch E X K) : Batch E X K :=
  match request N q e a.1 with
  | none => a
  | some U => (U,e::a.2)

def choose (N : ℕ) (q : Encode E X K) (L : List E) : Batch E X K :=
  L.foldr (receive N q) (blank,[])

structure Good (q : Encode E X K) (L : List E) (a : Batch E X K) : Prop where
  fit : Fit a.1
  choice : Choice (form q) L a.2
  legal : ∀ z, Legal a.1 z ↔ Solves (form q) a.2 z

variable {q : Encode E X K} {L : List E} {a : Batch E X K} {e : E}
    {U T : Store X K} {N : ℕ}

omit [DecidableEq X] [DecidableEq K] in
theorem legal_blank (z : X → K) : Legal blank z := by intro x; simp [blank]

omit [DecidableEq K] in
theorem good_empty (q : Encode E X K) : Good q [] (blank,[]) :=
  ⟨fit_blank,⟨List.Sublist.refl _,.nil,fun _ h => h⟩,
    fun z => iff_of_true (legal_blank z) (by simp [Solves])⟩

variable [Fintype X]

theorem request_none (h : Fit T) (size : Fintype.card X ≤ N) (g : request N q e T = none)
    {z : X → K} (hz : Legal T z) : form q e z = 0 := by
  cases w : q e with
  | none => simp [form,w]
  | some p =>
    simp [request,w] at g
    simpa [form,w] using offer_none h size g hz

theorem request_some (h : Fit T) (size : Fintype.card X ≤ N) (g : request N q e T = some U) :
    Fit U ∧ (∀ z, Legal U z ↔ Legal T z ∧ form q e z = 0) ∧
      ∃ z, Legal T z ∧ form q e z ≠ 0 := by
  cases w : q e with
  | none => simp [request,w] at g
  | some p =>
    simp [request,w] at g
    simpa [form,w] using offer_some h size g

theorem Good.receive (h : Good q L a) (size : Fintype.card X ≤ N) (e : E) :
    Good q (e::L) (Sparse.receive N q e a) := by
  cases g : request N q e a.1 with
  | none =>
    simp only [Sparse.receive,g]
    refine ⟨h.fit,⟨h.choice.sub.cons e,h.choice.free,?_⟩,h.legal⟩
    intro z hz
    exact solves_cons.mpr ⟨request_none h.fit size g ((h.legal z).mpr hz),h.choice.full z hz⟩
  | some U =>
    simp only [Sparse.receive,g]
    obtain ⟨fit,equiv,z,hz,nz⟩ := request_some h.fit size g
    refine ⟨fit,⟨h.choice.sub.cons₂ e,.cons h.choice.free ⟨z,(h.legal z).mp hz,nz⟩,?_⟩,?_⟩
    · intro x hx
      exact solves_cons.mpr ((solves_cons.mp hx).imp_right (h.choice.full x))
    · intro x
      simp only [equiv,h.legal,solves_cons,and_comm]

theorem choose_good (size : Fintype.card X ≤ N) (q : Encode E X K) (L : List E) :
    Good q L (choose N q L) := by
  induction L with
  | nil => exact good_empty q
  | cons e _ ih => exact ih.receive size e

theorem choose_correct (size : Fintype.card X ≤ N) (q : Encode E X K) (L : List E) :
    Choice (form q) L (choose N q L).2 := (choose_good size q L).choice

end FastLDMI.Blocking.Sparse
