import NR15.Run.Forest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}

namespace Forest
open Finset
variable {S : Finset ℕ} {d : Data} {r : Mem ℕ} {i j a b u v : ℕ}


theorem Good.attach_smaller (g : Good S d r) (ha : a ∈ S) (hb : b ∈ S)
    (p : r a = a) (q : r b = b) (ne : a ≠ b) (le : size d a ≤ size d b) :
    Good S (attach d a b) (redirect r a b) := by
  have pa := parent_attach g ha hb p q ne
  have rb : redirect r a b b = b := by simp [redirect,q,Ne.symm ne]
  have ra : redirect r a b a = b := by simp [redirect,p]
  have po : ∀ i, i ≠ a → (redirect r a b i = i ↔ r i = i) := by
    intro i ni
    by_cases t : r i = a
    · have h : i ≠ b := fun e => ne (t.symm.trans (by rw [e,q]))
      simp [redirect,t,Ne.symm ni,Ne.symm h]
    simp only [redirect,ite_eq_right t]
  have total : size d a + size d b = (block S (redirect r a b) b).card := by
    rw [block_union S r ne,g.members _ ha p,g.members _ hb q]
  constructor
  · intro i hi
    rw [pa]; split
    · exact hb
    exact g.closed _ hi
  · intro i hi
    unfold redirect
    split
    · exact hb
    exact g.root _ hi
  · intro i hi
    rw [pa]
    by_cases w : i = a
    · subst i; rw [ra,ite_eq_left rfl]
    rw [ite_eq_right w,po i w,g.atRoot i hi]
  · intro i hi
    rw [pa]
    split
    · subst i; rw [ra,rb]
    simp only [redirect,g.flat _ hi]
  · intro i hi
    unfold redirect
    split
    · exact rb
    simp only [g.fixed i hi]
    split <;> grind
  · intro i hi
    rw [size_attach]
    split
    · rw [total]; exact card_le_card (filter_subset ..)
    exact g.bound _ hi
  · intro i hi ni
    have ib : i ≠ b := fun e => ni (e ▸ rb)
    rw [size_attach,ite_eq_right ib,pa,size_attach]
    by_cases e : i = a
    · subst i; rw [ite_eq_left rfl,ite_eq_left rfl]; omega
    have h := g.ascend _ hi (fun t => ni ((po _ e).mpr t))
    rw [ite_eq_right e]; split
    next h1 => rw [h1] at h; omega
    exact h
  intro i hi f
  rw [size_attach]
  by_cases ij : i = b
  · rw [ite_eq_left ij,ij]; exact total
  have ni : i ≠ a := fun e => ne (by rw [← e,← f,e,ra])
  rw [ite_eq_right ij,block_away _ _ ni ij,g.members _ hi ((po _ ni).mp f)]

def merge (d : Data) (a b : ℕ) :=
  if a = b then d else if size d a ≤ size d b then attach d a b else attach d b a

def after (d : Data) (r : Mem ℕ) (a b : ℕ) :=
  if a = b then r else if size d a ≤ size d b then redirect r a b else redirect r b a

theorem fixed_merge : Fixed F (fun v : Data × ℕ × ℕ => merge v.1 v.2.1 v.2.2) := by
  circuit

theorem Good.merge (g : Good S d r) (ha : a ∈ S) (hb : b ∈ S)
    (p : r a = a) (q : r b = b) : Good S (merge d a b) (after d r a b) := by
  unfold Forest.merge after
  split
  · exact g
  next ne =>
    split
    · exact g.attach_smaller ha hb p q ne (by assumption)
    exact g.attach_smaller hb ha q p (Ne.symm ne) (by omega)

theorem after_iff (d : Data) (r : Mem ℕ) (a b i j : ℕ) :
    after d r a b i = after d r a b j ↔
      r i = r j ∨ r i = a ∧ r j = b ∨ r i = b ∧ r j = a := by
  unfold after redirect
  split_ifs <;> grind


end Forest

end NR15.Run
