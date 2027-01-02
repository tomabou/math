import NR15.Flag.Turn

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Phys.Bands NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {pack : Package F}

def tips (x : Digit.Frame F) :=
  let a := Branched.start x.1.2.2.1.1 0
  ∀ i : Fin (Digit.width x), 0 < Level.depth a i.val →
    Level.label a i.val (Level.depth a i.val) = x.1.2.2.1.2.2.2.1 i.val

theorem no_tips {x : Digit.Frame F} (a : ∀ i < Digit.width x, (x.1.2.2.1.1.2 i).2.1 = 0) :
    tips x := fun i h => False.elim ((a _ i.isLt).not_gt h)

theorem first_in (y : Refill.File F) (i k : ℕ) :
    let s := y.cell i k
    (if s.2.2.2.1 = 0 then s.1 else (s.2.2.2.2 0).2.1) = y.root i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if (y.write i k (y.cell i k)).2.2.2.1 = 0 then (y.write i k (y.cell i k)).1
      else ((y.write i k (y.cell i k)).2.2.2.2 0).2.1) = _
    rw [File.write]
    split
    · simp only [Pile.add,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false]
      dsimp only at ih
      by_cases b : (y.cell i k).2.2.2.1 = 0
      · rw [b,store_same]
        rw [ite_eq_left b] at ih
        exact ih
      rw [store_other _ _ (Ne.symm b)]
      rw [ite_eq_right b] at ih
      exact ih
    exact ih

theorem final_label (v₀ : pack.1.root = pack.2.1.2.1) :
    let x := Branched.start (convert pack).1 0
    ∀ i : Fin pack.1.width, 0 < Level.depth x i.val →
      Level.label x i.val (Level.depth x i.val) = pack.2.1.2.1 i.val := by
  intro x i h
  rw [Level.label,ite_eq_right h.ne',Nat.sub_self]
  change (pack.1.towers i.val).2.1 > 0 at h
  change ((pack.1.towers i.val).2.2 0).2.1 = _
  rw [← v₀]
  simp only [File.towers,File.line,tab_in _ _ i.isLt] at h ⊢
  have r := first_in pack.1 i.val pack.1.count
  dsimp only at r
  rwa [ite_eq_right h.ne'] at r

theorem turn_tips (t : Digit.Stage F) (x : Digit.Frame F) (u : Ordinary.Answer) :
    tips (turn t x u) := by
  apply final_label (pack:=rejoin (along (page t x u)))
  rw [Restart.rejoin,refolded_eq]
  rfl

end NR15.Root.High
