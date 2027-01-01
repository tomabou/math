import FastLDMI.DTree.Configure
import FastLDMI.HI.Code.Main

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Running shortest search on lists of named poles and pairs -/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}


def tag (α : P → T) (β : Q → V) : Axes P Q → Axes T V :=
  Sum.map α (Sum.map β β)

def restricted (A : LDMI.Mat (Axes T V) K) (α : P → T) (β : Q → V) :
    LDMI.Mat (Axes P Q) K :=
  fun i j => A (tag α β i) (tag α β j)

omit [Fintype T] [Fintype P] [Fintype Q] [Fintype V]
  [DecidableEq T] [DecidableEq V] [DecidableEq P] [DecidableEq Q] in
theorem restricted_alt (a : Alt A) (α : P → T) (β : Q → V) :
    Alt (restricted A α β) :=
  ⟨fun _ => a.diag _,fun _ _ => a.skew _ _⟩

omit [Fintype T] [Fintype P] [Fintype Q] [Fintype V]
  [DecidableEq T] [DecidableEq V] [DecidableEq P] [DecidableEq Q] in
theorem tag_inj (a : Function.Injective α) (b : Function.Injective β) :
    Function.Injective (tag α β) := by
  rintro (i|(i|i)) (j|(j|j)) e <;> simp [tag,a.eq_iff,b.eq_iff] at * <;> exact e

omit [Fintype T] [Fintype P] [Fintype Q] [Fintype V]
  [DecidableEq P] [DecidableEq Q] in
theorem tag_image (α : P → T) (β : Q → V) (t : Finset P) (s : Finset Q) :
    (axes t s).image (tag α β) = axes (t.image α) (s.image β) := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨j|(j|j),h,rfl⟩ <;> simpa [tag] using
      (mem_image_of_mem _ (by simpa using h))
  intro h
  rcases i with i|(i|i)
  · obtain ⟨j,k,rfl⟩ := mem_image.mp (mem_terminal.mp h)
    exact ⟨inl j,by simp [k],rfl⟩
  · obtain ⟨j,k,rfl⟩ := mem_image.mp (mem_first.mp h)
    exact ⟨inr (inl j),by simp [k],rfl⟩
  obtain ⟨j,k,rfl⟩ := mem_image.mp (mem_second.mp h)
  exact ⟨inr (inr j),by simp [k],rfl⟩

omit [DecidableEq P] [DecidableEq Q] in
theorem tag_test (a : Function.Injective α) (b : Function.Injective β)
    (A : LDMI.Mat (Axes T V) K) (t : Finset P) (s : Finset Q) :
    Reg A (axes (t.image α) (s.image β)) ↔ Reg (restricted A α β) (axes t s) := by
  rw [← tag_image]
  exact reg_image (tag_inj a b) (fun _ _ _ _ => rfl)

structure Win (T V : Type) where
  length : ℕ
  terms : List T
  pairs : List V

def Eligible (A : LDMI.Mat (Axes T V) K) (p : Finset T) (q : Finset V)
    (t : Finset T) (s : Finset V) :=
  t ⊆ p ∧ s ⊆ q ∧ t.card = 2 ∧ Reg A (axes t s)

def Correct (A : LDMI.Mat (Axes T V) K) (p : Finset T) (q : Finset V) :
    Option (Win T V) → Prop
  | none => ∀ t s, Eligible A p q t s → False
  | some x => Eligible A p q x.terms.toFinset x.pairs.toFinset ∧
      x.pairs.Nodup ∧ x.terms.Nodup ∧ x.pairs.length = x.length ∧
      ∀ t s, Eligible A p q t s → x.length ≤ s.card

end Match

end
end FastLDMI.DTree
