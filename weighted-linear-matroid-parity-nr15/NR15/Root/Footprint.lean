import NR15.Root.Sockets

/-! Compressed footprint and actual pivot addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Skew NR53.Wedge Finset Matrix Binary
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {i : J} {k : I} {X : Finset J} {Z : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}

def changes (a b : ∀ i, Y i) := univ.filter (fun i => a i ≠ b i)

@[simp] theorem mem_changes : i ∈ changes a b ↔ a i ≠ b i := by simp [changes]

def pivot (I : Type) (o a : ∀ i, Y i) (i : J) : Axis I Y :=
  if o i = a i then hub I Y i else plug I a i

def stepPair (I : Type) (o a b : ∀ i, Y i) (i : J) : Bool → Axis I Y
  | false => pivot I o a i
  | true => tip I b i

def next (o a b : ∀ i, Y i) (Z : Finset I) :=
  Binary.packet (stepPair I o a b) (unit Y) (changes a b) Z

def used (o a : ∀ i, Y i) (Z : Finset I) := next o o a Z

theorem step_injective :
    Function.Injective (axisOf (stepPair I o a b) (unit Y) X Z) := by
  rintro (⟨u,_|_⟩|u) (⟨v,_|_⟩|v) e
  all_goals simp only [axisOf,Sum.elim_inl,Sum.elim_inr,stepPair,pivot] at e
  all_goals try split_ifs at e
  all_goals simp only [hub,plug,tip,unit,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq] at e
  all_goals first
    | cases e
    | have y : u.val = v.val := congrArg Sigma.fst e
      rw [Subtype.ext y]
    | rw [Subtype.ext e]

theorem mem_next {x : Axis I Y} :
    x ∈ next o a b Z ↔
      (∃ i, a i ≠ b i ∧ (x = pivot I o a i ∨ x = tip I b i)) ∨ ∃ k ∈ Z, x = unit Y k := by
  rw [next,mem_packet]
  simp [stepPair,eq_comm]

@[simp] theorem next_unit : unit Y k ∈ next o a b Z ↔ k ∈ Z := by
  rw [mem_next]
  simp [pivot,apply_ite,unit,hub,plug,tip]

@[simp] theorem next_hub : hub I Y i ∈ next o a b Z ↔ a i ≠ b i ∧ o i = a i := by
  rw [mem_next]
  simp [pivot,apply_ite,unit,hub,plug,tip]

@[simp] theorem next_plug : plug I c i ∈ next o a b Z ↔ a i ≠ b i ∧ o i ≠ a i ∧ c i = a i := by
  rw [mem_next]
  simp only [pivot,eq_ite_iff,plug_eq]
  simp [unit,hub,plug,tip]

@[simp] theorem next_tip : tip I c i ∈ next o a b Z ↔ a i ≠ b i ∧ c i = b i := by
  rw [mem_next]
  simp only [pivot,eq_ite_iff,tip_eq]
  simp [unit,hub,plug,tip]

end NR15.Root.Board
