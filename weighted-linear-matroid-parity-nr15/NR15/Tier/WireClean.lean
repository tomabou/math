import NR15.Tier.WireEmpty
import NR15.Run.Compile

/-! Reset unused cells of an empty pile. The two legs of a dummy
pair may be on opposite sides, so an unused level-zero contact
must return zero even for a mixed-side query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F] {x : Cabinet F} {n : ℕ}

def prune (h : Pile F) : Pile F := if h.2.1 = 0 then (h.1,h.2.1,(blankPile F).2.2) else h
def clean (x : Cabinet F) : Cabinet F :=
  (x.1,tab (blankPile F) (width x) (fun i => prune (x.2 i)))

variable (l : width x = n)
include l

theorem pruned (i : Fin n) : (clean x).2 i.val = prune (x.2 i.val) :=
  tab_in (blankPile F) (fun i => prune (x.2 i)) (i.isLt.trans_eq l.symm)

theorem piles_same (i : Fin n) : Pile.Same (piles n x i) (piles n (clean x) i) := by
  unfold piles
  rw [pruned l,prune]
  split
  next h => exact ⟨rfl,rfl,fun i b => by omega⟩
  exact .refl _

theorem sanitised : Clean n (clean x) := by
  intro i m k
  have b : depth x i.val = 0 := (piles_same l i).height.trans m
  unfold reading
  rw [ite_eq_right (by decide),m,pruned l,prune,ite_eq_left (show (x.2 i.val).2.1 = 0 from b)]
  simp [edge,blankPile]

theorem neat (o : Ordered n x) : Ordered n (clean x) :=
  fun j => (o j).change fun i _ => .inr (piles_same l i)

theorem cache (a : Cached n x) : Cached n (clean x) := by
  intro i
  rw [pruned l,prune]
  split
  next h =>
    intro j b
    change j < (x.2 i.val).2.1 at b
    omega
  exact a i

theorem leaves : leafPrice n x = leafPrice n (clean x) :=
  funext fun i => original_eq i _ _ (piles_same l i)

variable {A : Matrix (Fin n) (Fin n) F} {u : Fin n → Fin n → F}
  {s p : Fin n → ℤ} {a root : Fin n → Fin n} {B : Matrix (Fin n) (Fin n) F}
theorem transfer (m : Settlement A root s p (piles n x) a B u) :
    Settlement A root s p (piles n (clean x)) a B u := by
  refine ⟨⟨m.view.fixed,fun j b =>
    (m.view.trees j b).change (fun i _ => .inr (piles_same l i)) (fun _ _ => rfl),
    m.view.cross⟩,m.sign,?_,fun i => (m.valid i).same (piles_same l i),m.alt,m.clean⟩
  intro j y
  obtain ⟨P,h⟩ := m.shelf j y
  exact ⟨P,h.move (fun _ _ => rfl) fun i _ => piles_same l i⟩

theorem matching (m : Active (row x n) s root (piles n x)) :
    Active (row (clean x) n) s root (piles n (clean x)) :=
  ⟨m.label,m.mate,fun i _k e t => m.equal _ _ e (t.trans_eq (piles_same l i).height.symm)⟩

end NR15.Tier.Wire.Reader
