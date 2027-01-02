import NR15.Root.DisplayFirstAdded

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
variable {F : Type} [Field F] [DecidableEq F] {X : Type}
  {i j k a b t l m n : ℕ} {Y Z : Cards F} {B C : Gate.Board}
  {T U V W : Finset ℕ} {g : ℕ → ℕ} {s q : Stack}

abbrev Deck := Stack × Mem Stack

def empty : Deck := (Stack.zero,fun _ => Stack.zero)
def put (d : Deck) (k i : ℕ) : Deck :=
  (if (d.2 k).1 = 0 then Stack.push d.1 k else d.1,store d.2 k (Stack.push (d.2 k) i))

def group (g : ℕ → ℕ) (T : Finset ℕ) (k : ℕ) := T.filter (fun i => g i = k)

theorem in_group : i ∈ group g T k ↔ i ∈ T ∧ g i = k := mem_filter

structure Sorted (s : Stack) (T : Finset ℕ) : Prop where
  list : Stack.Lists s T
  order : ∀ i j, i < j → j < s.1 → s.2 i < s.2 j

structure Stored (d : Deck) (g : ℕ → ℕ) (T : Finset ℕ) : Prop where
  names : Sorted d.1 (T.image g)
  members : ∀ k, Sorted (d.2 k) (group g T k)

variable {d : Deck}

theorem zero : Sorted Stack.zero ∅ := by
  refine ⟨⟨by simp [Stack.zero,support],rfl⟩,?_⟩
  intro i j _ p
  exact (Nat.not_lt_zero _ p).elim

theorem init : Stored empty g ∅ := by
  refine ⟨by rw [image_empty]; exact zero,?_⟩
  intro k
  simp only [group,filter_empty]; exact zero

variable (w : Sorted s T)
include w

theorem Sorted.more (p : ∀ j ∈ T, j < k) :
    Sorted (Stack.push s k) (insert k T) := by
  have u : k ∉ T := fun y => (p k y).false
  have h : Stack.Names _root_.id s T := by
    simpa [Stack.Names,support] using w.list.1
  refine ⟨⟨?_,by rw [card_insert_of_notMem u,← w.list.2];rfl⟩,?_⟩
  · simpa [Stack.Names,support] using h.push k
  intro i j a b
  change j < s.1+1 at b
  have c : i < s.1 := by omega
  rw [Stack.push];dsimp only
  rw [store_other _ _ c.ne]
  rcases (Nat.lt_succ_iff.mp b).eq_or_lt with rfl|f
  · rw [store_same];exact p _ (w.list.get c)
  rw [store_other _ _ f.ne]; exact w.order _ _ a f

theorem Sorted.pos (d : i ∈ T) : 0 < s.1 := by
  rw [w.list.2];exact card_pos.mpr ⟨_,d⟩

end NR15.Root.Pile
