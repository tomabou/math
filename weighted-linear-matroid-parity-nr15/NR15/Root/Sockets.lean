import NR15.Root.Gram

/-! One permanent physical matrix for the whole capped call. Socket
names are distinct even for equal weights and on repeated use of a
single slot. Only principal restrictions of this matrix are needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Skew NR53.Wedge Finset Matrix
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

abbrev Plain (I : Type) (Y : J → Type) := (I ⊕ J) ⊕ (Σ i, Y i)
abbrev Axis (I : Type) (Y : J → Type) := Plain I Y ⊕ (Σ i,Y i)
abbrev unit (Y : J → Type) (i : I) : Axis I Y := .inl (.inl (.inl i))
abbrev hub (I : Type) (Y : J → Type) (i : J) : Axis I Y := .inl (.inl (.inr i))
abbrev tip (I : Type) (a : ∀ i, Y i) (i : J) : Axis I Y := .inl (.inr ⟨i,a i⟩)
abbrev plug (I : Type) (a : ∀ i, Y i) (i : J) : Axis I Y := .inr ⟨i,a i⟩

def augmented (M : Matrix (Plain I Y) (Plain I Y) F) : Matrix (Axis I Y) (Axis I Y) F :=
  Matrix.of fun a b => match a,b with
  | .inl i, .inl j => M i j
  | .inl i, .inr j => if i = .inr j then -1 else 0
  | .inr i, .inl j => if j = .inr i then 1 else 0
  | .inr _, .inr _ => 0

variable {M : Matrix (Plain I Y) (Plain I Y) F}
theorem alternating (alt : Alt M) : Alt (augmented M) := by
  refine Wedge.alt_of_entries ?_ ?_
  · rintro (i|i)
    · exact alt.diagonal i
    · rfl
  rintro (i|i) (j|j)
  · exact alt.entry i j
  · simp [augmented]; split <;> simp
  · simp [augmented]; split <;> simp
  · simp [augmented]

def color (χ : Plain I Y → Bool) : Axis I Y → Bool :=
  Sum.elim χ (fun i => !(χ (.inr i)))

theorem graded {χ : Plain I Y → Bool} (h : Graded M χ Bool.not) :
    Graded (augmented M) (color χ) Bool.not := by
  rintro (i|i) (j|j) e
  · exact h i j e
  · by_cases t : i = .inr j
    · subst i; rfl
    exact (e (ite_eq_right t)).elim
  · by_cases t : j = .inr i
    · subst j; simp [color]
    exact (e (ite_eq_right t)).elim
  exact (e rfl).elim

theorem socket (M : Matrix (Plain I Y) (Plain I Y) F) (a : ∀ i, Y i) (i : J) :
    Schur.Socket (augmented M) (plug I a i) (tip I a i) where
  ne := by intro e; cases e
  row := by rintro (j|j) <;> simp [augmented,plug,tip]
  col := by rintro (j|j) <;> simp [augmented,plug,tip]

theorem restrict (S : Finset (Plain I Y)) :
    Schur.Nonsingular (augmented M) (S.image Sum.inl) ↔ Schur.Nonsingular M S :=
  (Binary.push_iff (K:=augmented M) Sum.inl_injective).symm

theorem tip_eq {a b : ∀ i, Y i} {i j : J} :
    tip I a i = tip I b j ↔ i = j ∧ a i = b i := by
  constructor
  · intro h
    have e := Sum.inr.inj (Sum.inl.inj h)
    have d := congrArg Sigma.fst e
    change i = j at d
    subst j
    exact ⟨rfl,eq_of_heq (Sigma.mk.inj e).2⟩
  rintro ⟨rfl,e⟩
  simp [tip,e]

theorem plug_eq {a b : ∀ i, Y i} {i j : J} :
    plug I a i = plug I b j ↔ i = j ∧ a i = b i := by
  simpa only [tip,plug,Sum.inl.injEq,Sum.inr.injEq] using
    (tip_eq (I:=I) (a:=a) (b:=b) (i:=i) (j:=j))

end NR15.Root.Board
