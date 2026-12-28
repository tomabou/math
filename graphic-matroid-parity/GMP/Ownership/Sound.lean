import GMP.Ownership.Rows
import GMP.Ownership.Grammar

/-! # Preservation of the layout at every program boundary -/

namespace GMP.Execution.Ownership

open Bundle Layout ScalarTrace

variable {F X Y Z W : Type}

def Aligned (a : Layout F X) (b : Layout F Y) (p : Action X Y) : Prop :=
  ∀ (x : X) (s : Bank), a.Fits x s.owners →
    b.Fits (p x s).result.1 (p x s).bank.owners

theorem rounds_aligned {a : Layout F X} {p : Action (ℕ × X) X}
    (h : Aligned (.pair .index a) a p) (n i : ℕ) :
    Aligned a a (rounds p n i) := by
  induction n generalizing i with
  | zero => exact fun _ _ e => e
  | succ n ih =>
    intro x s ok
    have first : Fits (Layout.index (F := F)) i .empty := blank_empty
    have step := h (i,x) (s.pair .empty) (first.pair ok)
    exact ih (i+1) _ _ step

theorem early_aligned {a : Layout F X} {p : Action (ℕ × X) (X × Bool)}
    (h : Aligned (.pair .index a) (.pair a .bit) p) (n i : ℕ) :
    Aligned a a (early p n i) := by
  induction n generalizing i with
  | zero => exact fun _ _ e => e
  | succ n ih =>
    intro x s ok
    have first : Fits (Layout.index (F := F)) i .empty := blank_empty
    have step := h (i,x) (s.pair .empty) (first.pair ok)
    rw [early]
    dsimp only
    split
    · exact step.left
    exact ih (i+1) _ (p (i,x) (s.pair .empty)).bank.left step.left

private theorem frame_aligned {a : Layout F X} {b : Layout F Y} {c : Layout F W}
    {p : Action X Y} (h : Aligned a b p) :
    Aligned (.pair c a) (.pair c b) (fun x s => beside x.1 s.owners.left (p x.2 s.right)) :=
  fun x s ok => ok.left.pair (h x.2 s.right ok.right)

private theorem bind_aligned {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
    {p : Action X Y} {q : Action Y Z}
    (h : Aligned a b p) (g : Aligned b c q) :
    Aligned a c (fun x s => follow (p x s) q) :=
  fun x s ok => g _ _ (h x s ok)

private theorem ask_aligned {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
    {d : Format F false W} (v : ReadView F X W) {p : Action W Y} {q : Action (X × Y) Z}
    (h : Aligned (plain d) b p) (g : Aligned (.pair a b) c q) :
    Aligned a c (fun x s =>
      follow (beside x s.owners (p (v.run x) (s.as (clear d)))) q) := by
  intro x s ok
  have y := h (v.run x) (s.as (clear d)) (plain_clear _ _)
  exact g _ _ (ok.pair y)

variable [Field F] [DecidableEq F]

theorem Typed.aligned {p : Code F X Y} {a : Layout F X} {b : Layout F Y}
    (h : Typed p a b) : Aligned a b (run p) := by
  induction h with
  | value m => exact fun _ _ ok => m.fits ok
  | observe => exact fun _ _ _ => plain_clear _ _
  | input m _ h => exact fun x s ok => h _ _ (m.fits ok)
  | output _ m h => exact fun x s ok => m.fits (h x s ok)
  | frame _ h => exact frame_aligned h
  | branch _ _ _ ht hf =>
    intro x s ok
    simp only [run,decideBranch]
    split
    · exact ht x s ok
    exact hf x s ok
  | bind _ _ g =>
    intro x s ok
    exact g _ _ (ok.pair (plain_clear _ _))
  | invoke _ _ _ h g => exact ask_aligned _ h g
  | pipe _ _ h g => exact bind_aligned h g
  | alloc => exact fun _ _ _ => fresh_plain _ _ _
  | extend => exact fun _ _ ok => ok.pair (fresh_plain _ _ _)
  | update m _ _ =>
    intro x s ok
    have e := m.fits ok
    exact ⟨e.1,e.left,plain_update _ e.right Array.size_setIfInBounds⟩
  | store m _ _ =>
    intro x s ok
    exact plain_update _ (m.fits ok) Array.size_setIfInBounds
  | reserve => exact fun _ s _ => ⟨s.next,rfl⟩
  | sparseWrite => exact fun _ _ ok => ok.left
  | fresh => exact fun _ _ _ => fresh_empty _ _
  | append => exact fun _ _ ok => ok.left.add _ ok.right
  | exchange => exact fun _ _ ok => ok.right.left.swap _ _ ok.right.right
  | loop _ _ h => exact fun x s ok => rounds_aligned h _ _ x s ok
  | untilFlag _ _ h => exact fun x s ok => early_aligned h _ _ x s ok

end GMP.Execution.Ownership
