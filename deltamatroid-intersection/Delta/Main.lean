module

public import Delta.Maximum
public import Delta.MatrixProgram

/-!
# Maximum-weight intersection of two linear delta-matroids

The main result is weighted_delta_intersection. The hypothesis MulProgram
requires a bounded square-product program in the primitive cost model,
including copying each result cell. The corollary cubic_delta_intersection has no
algorithmic hypothesis.

The bits, the two input matrices, both twists and the signed weights are
all supplied *after* the program. Each probability and each cost in the
theorem refers to that same program.
-/
@[expose] public section

namespace Delta
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E] {F : Type*} [Field F] [DecidableEq F]
    {t u : ℕ} {ω C c : ℝ}

/-- End-to-end contract for a fixed finite program at every input and
every tape, with no restriction on weight magnitude. -/
structure Solves (M : Machine E t u) (I : Input E F) (c time : ℝ) : Prop where
  sound : ∀ x Z, (M.run I x).value = some Z → I.Feas Z
  infeasible : (¬ ∃ Z, I.Feas Z) → ∀ x, (M.run I x).value = none
  empty : Fintype.card E = 0 → ∀ x, M.run I x = ⟨some ∅,1⟩
  success : 1 - ((Fintype.card E:ℝ)+1)^(-c) ≤ successProbability M I
  worst : ∀ x, ((M.run I x).cost:ℝ) ≤ time

theorem Exact.solves {M : Machine E t u} {I : Input E F} {z : ℕ} {b : ℝ}
    (h : Exact M I z) (hu : u = repeats (Fintype.card E) c) (hz : (z:ℝ) ≤ b) :
    Solves M I c b where
  sound x := (h.1 x).1
  infeasible he x := (impossible he (h.1 x).1).1
  empty he x := M.empty I x he
  success := h.probability hu
  worst x := ((Nat.cast_le (α := ℝ)).mpr (h.1 x).2).trans hz

/-- Theorem T. For positive N, the explicit bound is

    1200000000000000 · ⌈c⌉ · (C·40^(ω-2)+2) · N^(ω-1) · Λ · (⌈log₂(Λ+1)⌉+7)^32.

Here Λ is N plus the sum of absolute weights. All costs, including
sampling, comparison, setup, recovery and output, are worst case.
In characteristic two the diagonal is unrestricted. -/
theorem weighted_delta_intersection (E : Type) [Fintype E] [DecidableEq E]
    (F : Type*) [Field F] [DecidableEq F]
    (hw : 2 ≤ ω) (hC : 0 ≤ C) (mult : MulProgram F ω C) (hc : 0 < c) :
    let N := Fintype.card E
    ∃ M : Machine E (width N) (repeats N c), ∀ I : Input E F,
      Solves M I c (bound ω C ⌈c⌉₊ N I.size) := by
  intro n
  by_cases he : n = 0
  · obtain ⟨M,hM⟩ := exact_empty E he F (width n) (repeats n c)
    exact ⟨M,fun I => (hM I).solves rfl (by rw [bound,ite_eq_left he]; norm_num)⟩
  have hn := Nat.pos_of_ne_zero he
  have sq := (mult.certified hC).available hw hC n
  obtain ⟨M,hM⟩ := exact_nonempty sq hn (le_refl (40*n)) (width_pos hn) (width_bounds hn).1
    (repeats n c)
  exact ⟨M,fun I => (hM I).solves rfl
    (cost_bound hw hC hn I.size_lower (Nat.ceil_pos.mpr hc))⟩

/-- A closed instance for every input field with unit-cost zero tests,
obtained by expanding the ordinary coefficientwise square product. -/
theorem cubic_delta_intersection (E : Type) [Fintype E] [DecidableEq E]
    (F : Type*) [Field F] [DecidableEq F] (hc : 0 < c) :
    let N := Fintype.card E
    ∃ M : Machine E (width N) (repeats N c), ∀ I : Input E F,
      Solves M I c (bound 3 17 ⌈c⌉₊ N I.size) :=
  weighted_delta_intersection E F (by norm_num) (by norm_num) (cubic_program F) hc

end
end Delta
