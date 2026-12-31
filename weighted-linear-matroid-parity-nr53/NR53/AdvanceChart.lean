import NR53.SwapResult
import NR53.Batch

/-! For arbitrary completed solutions with nested unpaired sets,
the number of columns to change is twice the number of added pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Elim
variable {F : Type} [Field F] {r p b : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r}
  {a a' : Roster} {o : Order J S a} {q : Order K T a'}
namespace Swap
variable [DecidableEq F] {x : Input F} {u v : Answer}
  {h : Order (pairsAt x u) (unitsAt x u) a}
  {j : Order (pairsAt x v) (unitsAt x v) a'}

structure Passage (x : Input F) (u v : Answer) (b : ℕ) : Prop where
  initial : Valid (x,u)
  final : Valid (x,v)
  subset : unitsAt x v ⊆ unitsAt x u
  count : 2*(pairsAt x v \ pairsAt x u).card = b

omit [DecidableEq F] in
theorem of_window {d m : ℕ}
    (w : Window x.matrix (pairsAt x u) (unitsAt x u) (pairsAt x v) (unitsAt x v) d m) :
    Passage x u v (m*(d+1)) :=
  ⟨w.ends.1,w.ends.2.1,w.ends.2.2.2.1,w.width.2.1⟩

variable (z : Passage x u v b)
include z
omit [DecidableEq F] in
theorem bound : b ≤ x.rows := by
  have h : 2*(pairsAt x v).card + (unitsAt x v).card = x.rows := z.final.2
  have := Finset.card_le_card (sdiff_subset (s := pairsAt x v) (t := pairsAt x u))
  have := z.count
  omega

omit [DecidableEq F] in
theorem changes (h : Order (pairsAt x u) (unitsAt x u) a)
    (j : Order (pairsAt x v) (unitsAt x v) a') :
    (missing h (pairsAt x v) (unitsAt x v)).card = b ∧
    (missing j (pairsAt x u) (unitsAt x u)).card = b := by
  have a : 2*(pairsAt x u).card+(unitsAt x u).card = x.rows := z.initial.2
  have c : 2*(pairsAt x v).card+(unitsAt x v).card = x.rows := z.final.2
  have := card_sdiff_add_card_inter (pairsAt x u) (pairsAt x v)
  have k := card_sdiff_add_card_inter (pairsAt x v) (pairsAt x u)
  rw [inter_comm] at k
  have := card_sdiff_add_card_eq_card z.subset
  have := z.count
  rw [missing_size,missing_size,sdiff_eq_empty_iff_subset.mpr z.subset,card_empty]
  omega

def update (x : Input F) (u v : Answer) (a : Roster) (C : Grid F) :=
  let a' := roster (x,v)
  let l := addresses x.rows x.pairs a a' u v
  (a',applyPlan x.rows x.pairs (spanSize x) a' l C)

def data (x : Input F) (u : Answer) := (roster (x,u),coords x (roster (x,u)))

theorem exact_update :
    update x u v (data x u).1 (data x u).2 = data x v ∧
    (difference x.rows x.pairs (roster (x,u)) v).1 = b ∧
    (difference x.rows x.pairs (roster (x,v)) u).1 = b := by
  obtain ⟨h⟩ := z.initial.order
  obtain ⟨j⟩ := z.final.order
  obtain ⟨y,y'⟩ := changes z h j
  obtain ⟨l,f,m,k⟩ := diff_list h v b y
  obtain ⟨l',f',m',k'⟩ := diff_list j u b y'
  let g : Switch h j b := ⟨f,f',m,m',z.subset⟩
  exact ⟨Prod.ext rfl (apply_ok g z.initial z.final l k l' k'),l,l'⟩

end Swap
end NR53.Ordinary
