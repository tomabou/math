import FastLDMI.Blocking.PairBasis

/-!
Two sparse pivot rows. Start in the shorter active column. Every
unsuccessful probe in the longer column occurs in the shorter one,
so the number of rejected probes is bounded by the shorter length.
-/

namespace FastLDMI.Blocking.Forest
open Root Sparse Finset

abbrev Bag (I : Type) := ℕ × List I
abbrev Columns (X I : Type) := X → Bag I

variable {I X K : Type} [Field K]

structure Indexed (A : I → Prop) (B : I → X → K) (C : Columns X I) : Prop where
  length : ∀ x, (C x).1 = (C x).2.length
  unique : ∀ x, (C x).2.Nodup
  mem : ∀ i x, i ∈ (C x).2 ↔ A i ∧ B i x ≠ 0

variable {A : I → Prop} {B : I → X → K} {C : Columns X I} {x y : X} {i : I}

theorem Indexed.first (h : Indexed A B C) (w : (C x).2.head? = some i) :
    A i ∧ B i x ≠ 0 := (h.mem _ _).mp (List.mem_of_mem_head? w)

theorem Indexed.empty (h : Indexed A B C) (w : (C x).2.head? = none) : ¬live A B x := by
  rintro ⟨i,g⟩
  have u := (h.mem i x).mpr g
  rw [List.head?_eq_none_iff.mp w] at u
  exact List.not_mem_nil u

theorem Indexed.rows (h : Indexed A B C) (w : (C x).2.head? = some i)
    (zero : ∀ j ∈ (C x).2 ++ (C y).2, minor B i j x y = 0) :
    Dep A B x y := by
  have nz := (h.first w).2
  have bad (j) (hj : A j) : minor B i j x y = 0 := by
    by_cases d : B j x ≠ 0
    · exact zero _ (List.mem_append_left _ ((h.mem j x).mpr ⟨hj,d⟩))
    by_cases e : B j y ≠ 0
    · exact zero _ (List.mem_append_right _ ((h.mem j y).mpr ⟨hj,e⟩))
    simp [minor,cross,pairAt,not_ne_iff.mp d,not_ne_iff.mp e]
  intro r hr s hs
  have n : pairAt B x y i ≠ 0 := fun e => nz (congrArg Prod.fst e)
  exact cross_trans n (by rw [cross_rev,neg_eq_zero]; exact bad _ hr) (bad _ hs)

variable [DecidableEq K]

def sep (B : I → X → K) (x y : X) (i j : I) := decide (minor B i j x y ≠ 0)

def direct (B : I → X → K) (C : Columns X I) (x y : X) : Pair I :=
  match (C x).2.head? with
  | none => (C y).2.head?.map fun j => (j,none)
  | some i => some (i,((C x).2 ++ (C y).2).find? (sep B x y i))

def pivots (B : I → X → K) (C : Columns X I) (x y : X) :=
  if (C x).1 ≤ (C y).1 then direct B C x y else direct B C y x

theorem direct_basis (h : Indexed A B C) (x y : X) : Basis A B x y (direct B C x y) := by
  rw [direct]
  cases e : (C x).2.head? with
  | none =>
    have z := h.empty e
    cases g : (C y).2.head? with
    | none => exact .zero z (h.empty g)
    | some i =>
      have u := h.first g
      exact .one u.1 (.inr u.2) (fun i hi j hj => by
        simp [minor,cross,pairAt,no_live z i hi,no_live z j hj])
  | some i =>
    obtain ⟨hi,nz⟩ := h.first e
    simp only []
    cases g : ((C x).2 ++ (C y).2).find? (sep B x y i) with
    | none =>
      have k := List.find?_eq_none.mp g
      simp only [sep,decide_eq_true_eq,not_not] at k
      exact .one hi (.inl nz) (h.rows e k)
    | some j =>
      have hj := List.mem_of_find?_eq_some g
      have aj := (List.mem_append.mp hj).elim
        (fun u => ((h.mem _ _).mp u).1) (fun u => ((h.mem _ _).mp u).1)
      exact .two hi aj (by simpa [sep] using List.find?_some g)

theorem pivots_basis (h : Indexed A B C) (x y : X) : Basis A B x y (pivots B C x y) := by
  unfold pivots
  split
  · exact direct_basis h _ _
  exact (direct_basis h _ _).flip

theorem misses_short (h : Indexed A B C) (e : (C x).2.head? = some i) (y : X) :
    (misses (sep B x y i) (C y).2).length ≤ (C x).2.length := by
  classical
  have n := (misses_sub (sep B x y i) (C y).2).nodup (h.unique y)
  rw [← List.toFinset_card_of_nodup n,← List.toFinset_card_of_nodup (h.unique x)]
  apply card_le_card
  intro j hj
  have g := List.mem_toFinset.mp hj
  have z := missed g
  simp [sep] at z
  have u := (misses_sub _ _).subset g
  obtain ⟨aj,hj⟩ := (h.mem _ _).mp u
  apply List.mem_toFinset.mpr
  refine (h.mem _ _).mpr ⟨aj,?_⟩
  intro w
  exact mul_ne_zero (h.first e).2 hj (by simpa [minor,cross,pairAt,w] using z)

end FastLDMI.Blocking.Forest
