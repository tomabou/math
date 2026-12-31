import NR53.FlexRule
import NR53.FlexPass

/-! Correctness of the constant-time tests for each possible transfer. Equality of the two scalar row counts detects inclusion because one row set is a subset of the other. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

def rows (n m : ℕ) (p : Mem ℕ) (r : ℕ) :=
  (region p r n).filter (fun i => i < m)

theorem row_mem : i ∈ rows n m p r ↔ i < n ∧ p i = r ∧ i < m := by
  simp [rows,region,and_assoc]

theorem Refines.row_eq (a : Refines n p u) (l : m ≤ n) (y : u r = r) :
    (rows n m p r).card = (rows n m u r).card ↔ ∀ j < m, u j = r → p j = r := by
  have h : rows n m p r ⊆ rows n m u r := by
    intro i b
    obtain ⟨d,e,x⟩ := row_mem.mp b
    exact row_mem.mpr ⟨d,by rw [← a _ d,e,y],x⟩
  constructor
  · intro g j b v
    have t : j ∈ rows n m u r := row_mem.mpr ⟨b.trans_le l,v,b⟩
    rw [← eq_of_subset_of_card_le h g.ge] at t
    exact (row_mem.mp t).2.1
  intro g
  refine congrArg Finset.card (Subset.antisymm h ?_)
  intro i b
  obtain ⟨d,e,x⟩ := row_mem.mp b
  exact row_mem.mpr ⟨d,g i x e,x⟩

theorem counted (a : p r = r) : 2 < (tally m p n r).1 ↔ Large n p r := by
  rw [cardinalities.1,Large,group,a]
  rfl

theorem check_keep (a : Refines n p u) (l : m ≤ n) (v : u r = r) :
    keep (tables n m p u) r = true ↔ Retains n m p u r := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,Retains,and_assoc]
  dsimp only [tables]
  apply and_congr_right
  intro e
  rw [counted e,cardinalities.2,cardinalities.2]
  exact and_congr_right (fun _ => a.row_eq l v)

theorem check_send (a : Refines n p u) (l : m ≤ n) :
    sendAt (tables n m p u) o r = true ↔ Bulk n m p u o r := by
  cases o
  · simp only [sendAt,ite_false,Bool.false_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,decide_eq_true_eq,ne_eq,Bulk,and_assoc]
    apply and_congr_right
    intro e
    change u r = r at e
    change (2 < (tally m u n r).1 ∧ ¬ keep (tables n m p u) r = true) ↔ _
    rw [counted e,check_keep a l e]
  · simp only [sendAt,ite_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      decide_eq_true_eq,ne_eq,Bulk,and_assoc]
    apply and_congr_right
    intro e
    change p r = r at e
    change (2 < (tally m p n r).1 ∧ _) ↔ _
    rw [counted e]
    rfl

theorem check_free (a : Refines n p u) (l : m ≤ n) (v : Classes n u) (x : r < n) :
    freeAt (tables n m p u) o r = true ↔ Detach n m p u o r := by
  simp only [freeAt,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,decide_eq_true_eq,Detach,and_assoc]
  apply and_congr_right
  intro e
  change p r = r at e
  change (¬ 2 < (tally m p n r).1) ∧ 2 < (tally m u n (u r)).1 ∧
    (o = true ∨ keep (tables n m p u) (u r) = true) ↔ _
  rw [counted e,counted (v.fixed r x),large_congr (v.fixed r x),check_keep a l (v.fixed r x)]

/-! Every genuinely changed direction is covered by a full transfer at its previous pivot or a local transfer at the finer class. Root changes in isolated pairs are free. -/
section

def landing (p u : Mem ℕ) (up : Bool) := if up then u else p

structure Crossing (n m : ℕ) (p u : Mem ℕ) : Prop where
  size : m ≤ n
  fine : Classes n p
  coarse : Classes n u
  refines : Refines n p u
  marked : Wooded n m p

namespace Crossing
variable (cr : Crossing n m p u)
include cr

theorem fromClasses (o : Bool) : Classes n (basisOf p u o) := by
  cases o;exact cr.coarse;exact cr.fine

theorem toClasses (o : Bool) : Classes n (landing p u o) := by
  cases o;exact cr.fine;exact cr.coarse

theorem altered (x : i < n)
    (a : ¬Common n (basisOf p u o) (landing p u o) i) :
    Bulk n m p u o (basisOf p u o i) ∨ Detach n m p u o (p i) := by
  have j := cr.fine.fixed _ x
  have z := cr.coarse.fixed _ x
  have d := cr.refines _ x
  have b : Large n u i := by
    by_contra t
    have k := cr.refines.persists cr.fine cr.coarse x t
    cases o
    · exact a k.symm
    exact a k
  have f := (large_congr d).mpr b
  have c := (large_congr j (n:=n))
  cases o
  · change ¬Common n u p i at a
    by_cases t : Retains n m p u (u i)
    · have v : ¬Large n p i := fun w =>
        a (Or.inl ⟨b,w,(t.unique cr.size cr.refines cr.marked x rfl w).symm⟩)
      exact Or.inr ⟨j,mt c.mp v,f,Or.inr (by rw [d];exact t)⟩
    exact Or.inl ⟨z,(large_congr z).mpr b,t⟩
  · change ¬Common n p u i at a
    by_cases t : Large n p i
    · exact Or.inl ⟨j,c.mpr t,fun y => a (Or.inl ⟨t,b,y.symm.trans d⟩)⟩
    exact Or.inr ⟨j,mt c.mp t,f,Or.inl rfl⟩

end Crossing

end

end NR53.Held.Online.Flex
