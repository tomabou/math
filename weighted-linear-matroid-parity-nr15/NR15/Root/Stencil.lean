import NR15.Root.Notify

/-! Numeric input and work measure for the sparse traversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}

abbrev Stencil (F : Type) := (Table F × Mem Stack) × Mem Stack × Mem Bool × ℕ
def contact (x : Stencil F) := x.1.1.2
def link (x : Stencil F) := x.1.2
def list (x : Stencil F) := x.2.1
def color (x : Stencil F) := x.2.2.1
def cap (x : Stencil F) := x.2.2.2
def unit (x : Stencil F) (μ : Mem ℕ) (j : ℕ) := 1+(link x j).1+μ (j+1)
def units (x : Stencil F) (μ : Mem ℕ) (e : I → ℕ) (S : Finset I) :=
  ∑ i ∈ S, unit x μ (e i)

structure Valid (K : Matrix I I F) (L : I → H) (δ : I → Finset I) (e : I → ℕ)
    (χ : I → Bool) (x : Stencil F) (μ : Mem ℕ) (A : Finset I) : Prop where
  white : ∀ i j, χ i = χ j → K i j = 0
  matrix : Table.Realizes K e x.1.1 A
  symmetry : Symmetric (edges K δ)
  links : Links L δ
  numbered : Function.Injective e
  graph : ∀ i ∈ A, Stack.Names e (link x (e i)) (δ i)
  adjacency : ∀ i ∈ A, list x (e i) = Stack.cat (contact x (e i)) (link x (e i))
  palette : ∀ i, color x (e i) = χ i
  width : ∀ i ∈ A, ∀ j ∈ A, χ i = χ j → (contact x (e i)).1 ≤ μ (e j+1)
  size : (names e).card ≤ cap x

variable {x : Stencil F} {μ : Mem ℕ}

theorem Valid.sub (v : Valid K L δ e χ x μ A) (b : T ⊆ A) :
    Valid K L δ e χ x μ T :=
  ⟨v.white,⟨fun _ t => v.matrix.1 _ (b t),fun _ t => v.matrix.2 _ (b t)⟩,
    v.symmetry,v.links,v.numbered,fun _ t => v.graph _ (b t),fun _ t => v.adjacency _ (b t),
    v.palette,fun _ t _ u => v.width _ (b t) _ (b u),v.size⟩

theorem Valid.names (v : Valid K L δ e χ x μ A) (g : i ∈ A) :
    Stack.Names e (list x (e i)) (edges K δ i) := by
  rw [v.adjacency i g]
  exact (Stack.Names.cat (v.matrix.2 i g) (v.graph i g))

theorem Valid.length (v : Valid K L δ e χ x μ A) (g : i ∈ A) :
    1+(list x (e i)).1 ≤ unit x μ (e i) := by
  have h := v.width i g i g rfl
  rw [v.adjacency _ g,Stack.cat_len,unit]
  omega

theorem part_units (x : Stencil F) (μ : Mem ℕ) (e : I → ℕ) (E : I → Finset I) (A : Finset I) :
    units x μ e (core E A) + units x μ e (rim E A) = units x μ e A :=
  sum_sdiff (rim_sub _ _)

theorem units_card (x : Stencil F) (μ : Mem ℕ) (e : I → ℕ) (A : Finset I) :
    A.card ≤ units x μ e A := by
  exact le_trans (show A.card ≤ ∑ _i ∈ A, (1:ℕ) by simp)
    (sum_le_sum (fun i _ => by unfold unit; omega))

end NR15.Root.DNS.Layers
