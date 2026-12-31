import NR53.BranchOrderProgram
import NR53.BundleListPaid

/-! Binary search on a table of buckets. Only within-bucket monotonicity is required of the indicator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Borders
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}

abbrev Lines := (ℕ × ℕ) × Mem ℕ × Mem ℕ

def stripe (a : Lines) (i : ℕ) := a.2.1 (a.2.2 i)

structure Arranged (a : Lines) : Prop where
  onto : ∀ i < a.1.1, ∃ j < a.1.1, a.2.2 j = i
  small : ∀ i < a.1.1, a.2.2 i < a.1.1
  inj : ∀ i < a.1.1, ∀ j < a.1.1, a.2.2 i = a.2.2 j → i = j
  upper : ∀ i < a.1.1, stripe a i < a.1.2
  mono : ∀ i j, i ≤ j → j < a.1.1 → stripe a i ≤ stripe a j

def Suffix (a : Lines) (f : ℕ → Bool) :=
  ∀ i j, i ≤ j → j < a.1.1 → stripe a i = stripe a j →
    f (a.2.2 i) = true → f (a.2.2 j) = true

def ask (a : Lines) (f : ℕ → Bool) (b i : ℕ) :=
  decide (a.1.1 ≤ i) || decide (b < stripe a i) ||
    (decide (b = stripe a i) && f (a.2.2 i))

def cut (a : Lines) (f : ℕ → Bool) (b : ℕ) :=
  Bisect.boundary (ask a f b) a.1.1

theorem last (a : Lines) (f : ℕ → Bool) (b : ℕ) : ask a f b a.1.1 = true := by
  simp [ask]

theorem cut_le (a : Lines) (f : ℕ → Bool) (b : ℕ) : cut a f b ≤ a.1.1 :=
  (Bisect.spec (last a f b)).1

theorem ask_iff (l : i < a.1.1) :
    ask a f b i = true ↔ b < stripe a i ∨ b = stripe a i ∧ f (a.2.2 i) = true := by
  simp [ask,l.not_ge]

theorem ask_right (h : Arranged a) (p : Suffix a f) (u : i ≤ j) (v : j < a.1.1)
    (y : ask a f b i = true) : ask a f b j = true := by
  have g := h.mono _ _ u v
  rw [ask_iff v]
  rcases (ask_iff (u.trans_lt v)).mp y with l|⟨l,r⟩
  · exact .inl (l.trans_le g)
  rcases g.eq_or_lt with z|z
  · exact .inr ⟨l.trans z,p _ _ u v z r⟩
  exact .inl (l ▸ z)

theorem after_cut (h : Arranged a) (p : Suffix a f) (v : i < a.1.1) :
    cut a f b ≤ i ↔ ask a f b i = true := by
  obtain ⟨l,s,e⟩ := Bisect.spec (last a f b)
  change cut a f b ≤ a.1.1 at l
  change 0 < cut a f b → ask a f b (cut a f b-1) = false at e
  refine ⟨fun u => ask_right h p u v s,fun y => ?_⟩
  by_contra g
  have z := ask_right h p (show i ≤ cut a f b - 1 by omega) (by omega) y
  rw [e (by omega)] at z
  exact Bool.noConfusion z

/-! Derive a valid search table from the stored branch ranks. A last bucket also covers the empty row side. -/
section
open Phys Phys.BranchOrder
variable {c : BranchOrder.Chart F} {D₀ : ℕ}

def directory (c : BranchOrder.Chart F) (d : ℕ) : Lines :=
  ((c.1.1,c.1.2+c.1.2+1),majors c.1.1 c.1.2 (BranchOrder.layout c),undo c d)

theorem aligned (q : Short c D₀) (u : i ≤ j) (v : j < c.1.1) :
    stripe (directory c D₀) i ≤ stripe (directory c D₀) j ∧
      (stripe (directory c D₀) i = stripe (directory c D₀) j →
        (place c (undo c D₀ i)).2 ≤ (place c (undo c D₀ j)).2) := by
  obtain ⟨l,r⟩ := BranchOrder.inverse q (u.trans_lt v)
  obtain ⟨b,t⟩ := BranchOrder.inverse q v
  have w := increasing q l b (r.trans_le (u.trans t.ge))
  simp only [stripe,directory,major_eq l,major_eq b]
  exact w

theorem arranged (q : Short c D₀) : Arranged (directory c D₀) := by
  refine ⟨fun i h => ⟨_,(rank_perm q).2 _ h,undone q h⟩,fun i h => (BranchOrder.inverse q h).1,
    fun i h j e z => ?_,fun i h => ?_,fun i j e z => (aligned q e z).1⟩
  · exact (BranchOrder.inverse q h).2.symm.trans
      ((congrArg (ranks c D₀) z).trans (BranchOrder.inverse q e).2)
  exact Nat.lt_succ_of_le (long_keys c _ (BranchOrder.inverse q h).1)

end

end NR53.Reserve.Borders
