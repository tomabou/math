import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-!
# A parent forest represented by one artificial root

The traversal code will operate on plain indices. Its only input
about inclusion is the immediate parent of each index. The ranking
and the generated ancestor relation are used in proofs only.
-/

namespace GMP.Panels.Ancestry

structure Tree where
  size : ℕ
  parent : ℕ → ℕ
  root : 0 < size
  fixed : parent 0 = 0
  bounded : ∀ x < size, parent x < size
  rank : ℕ → ℕ
  decreases : ∀ x, 0 < x → x < size → rank (parent x) < rank x
  height : ℕ
  within : ∀ x < size, rank x ≤ height

namespace Tree

variable {F : Tree} {x y z a b c : ℕ}

structure Child (F : Tree) (x y : ℕ) : Prop where
  pos : 0 < y
  valid : y < F.size
  tab : F.parent y = x

theorem Child.lt (h : F.Child x y) : F.rank x < F.rank y :=
  h.tab ▸ F.decreases y h.pos h.valid

theorem Child.left (h : F.Child x y) : x < F.size := h.tab ▸ F.bounded y h.valid

theorem edge (F : Tree) (hy : 0 < y) (vy : y < F.size) : F.Child (F.parent y) y :=
  ⟨hy,vy,rfl⟩

inductive Below (F : Tree) (x : ℕ) : ℕ → Prop where
  | here : Below F x x
  | step {y z : ℕ} (trail : Below F x y) (edge : Child F y z) : Below F x z

theorem Child.below (h : F.Child x y) : F.Below x y := .step .here h

namespace Below

theorem trans (h : F.Below x y) (k : F.Below y z) : F.Below x z := by
  induction k with
  | here => exact h
  | step _ e ih => exact ih.step e

theorem le (h : F.Below x y) : F.rank x ≤ F.rank y := by
  induction h with
  | here => exact le_rfl
  | step _ e ih => exact ih.trans e.lt.le

theorem first (h : F.Below x y) : x = y ∨ ∃ z, F.Child x z ∧ F.Below z y := by
  induction h with
  | here => exact .inl rfl
  | step _ e ih =>
    rcases ih with rfl|⟨z,b,k⟩
    · exact .inr ⟨_,e,.here⟩
    · exact .inr ⟨_,b,k.step e⟩

theorem last (h : F.Below x y) : x = y ∨ F.Below x (F.parent y) ∧ 0 < y ∧ y < F.size := by
  cases h with
  | here => exact .inl rfl
  | step k e => exact .inr ⟨e.tab.symm ▸ k,e.pos,e.valid⟩

theorem eq_or_lt (h : F.Below x y) : x = y ∨ F.rank x < F.rank y :=
  h.first.imp_right fun ⟨_,e,k⟩ => e.lt.trans_le k.le

theorem right (h : F.Below x y) (hx : x < F.size) : y < F.size := by
  rcases h.last with rfl|k
  · exact hx
  · exact k.2.2

theorem common (h : F.Below x z) (k : F.Below y z) : F.Below x y ∨ F.Below y x := by
  induction h with
  | here => exact .inr k
  | step path e ih =>
    rcases k.last with rfl|p
    · exact .inl (path.step e)
    · exact ih (e.tab ▸ p.1)

end Below

theorem Child.unique (l : F.Child x y) (r : F.Child x z) (under : F.Below y z) : y = z := by
  rcases under.last with eq|p
  · exact eq
  · have back := p.1.le
    rw [r.tab] at back
    exact (not_lt_of_ge back l.lt).elim

theorem Child.meet (l : F.Child x y) (r : F.Child x z) (a : F.Below y c)
    (b : F.Below z c) : y = z :=
  (a.common b).elim (l.unique r) (fun h => (r.unique l h).symm)

theorem all (F : Tree) (x : ℕ) (hx : x < F.size) : F.Below 0 x := by
  suffices ∀ k, ∀ y < F.size, F.rank y < k → F.Below 0 y by exact this _ _ hx (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro y hy bound
    by_cases e : y = 0
    · subst y; exact .here
    have b := F.edge (y := y) (by omega) hy
    exact (ih _ b.left (by have := b.lt; omega)).step b

def Owns (F : Tree) (x a : ℕ) : Prop :=
  (x = 0 ∧ a = 0) ∨ (F.Child 0 a ∧ F.Below a x)

theorem Owns.unique (u : F.Owns x a) (v : F.Owns x b) : a = b := by
  rcases u with ⟨rfl,rfl⟩|⟨l,t⟩ <;> rcases v with ⟨e,rfl⟩|⟨r,s⟩
  · rfl
  · exact (not_lt_of_ge s.le r.lt).elim
  · subst x; exact (not_lt_of_ge t.le l.lt).elim
  · exact l.meet r t s

theorem Owns.step (u : F.Owns x a) (h : F.Child x y) :
    F.Owns y (if x = 0 then y else a) := by
  by_cases z : x = 0
  · subst x
    exact .inr ⟨h,.here⟩
  rw [ite_eq_right z]
  obtain ⟨e,k⟩ := u.resolve_left (fun w => z w.1)
  exact .inr ⟨e,k.step h⟩

end Tree
end GMP.Panels.Ancestry
