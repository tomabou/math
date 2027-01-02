import NR15.Tier.IhPaid
import NR15.Tier.IdChoice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset Recovery Rack Recovery.Book
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : Board} {g : Grid F} {u : Register F} {t : ℕ}


def Board.go (x : Board) (g : Grid F) : Bool × Ordinary.Answer :=
  let a := x.bloom g
  if decide (0 < a.r) then (decide (a.report.1 ≤ a.r),a.report.2)
  else (false,(fun _ => false),(fun _ => false))

theorem Board.won (h : (x.go g).1 = true) :
    0 < (x.bloom g).r ∧ (x.bloom g).report.1 ≤ (x.bloom g).r ∧
    (x.go g).2 = (x.bloom g).one := by
  unfold Board.go at *
  dsimp only at *
  split at h
  next q =>
    rw [ite_eq_left q]
    exact ⟨of_decide_eq_true q,of_decide_eq_true h,rfl⟩
  contradiction

theorem Board.lost (h : (x.go g).1 ≠ true) :
    (x.bloom g).r < (x.bloom g).report.1 ∨ (x.bloom g).r = 0 := by
  simp only [Board.go,decide_eq_true_eq] at h
  split at h
  next q =>
    exact .inl (lt_of_not_ge (fun t => h (decide_eq_true t)))
  next q => exact .inr (Nat.eq_zero_of_not_pos q)

variable (a : I → Board) (b : I → Grid F)
    (h : Budget T) (s : ∀ i, ((a i).n:ℝ) ≤ T i)
    (m : ∀ i, Ordinary.HI.runTime ((a i).bloom (b i)).baseInput ≤ T i)
include h s
theorem pay_range :
    Paid F (fun i => (b i,a i)) (fun i => ((a i).bloom (b i)).r) T := by
  have l := (pay_loom_lit a h s b).fst.snd.snd.snd
  have v := Fixed.var (F:=F) (X:=ℕ × ℕ)
  exact ((pay_offset_lit a b h s).pair l).thenFixed (((Fixed.num 2).times v.fst).inc v.snd) h

include m
theorem pay_go : Paid F (fun i => (b i,a i)) (fun i => (a i).go (b i)) T := by
  let q := fun i => (a i).bloom (b i)
  let d := fun i => decide (0 < (q i).r)
  have t := pay_range a b h s
  have r := t.thenFixed ((Fixed.num 0).lt Fixed.var) h
  apply Paid.split (p:=d) h r
  · let J := {i // d i = true}
    have u : Budget (fun i : J => T i) := fun i => h i
    have k := ((pay_loom_lit a h s b).pull (Subtype.val : J → I)).seq
      ((Loom.paid_report (fun i : J => q i)
        (fun i => of_decide_eq_true i.property)).mono fun i => m i)
    let v := Fixed.var (F:=F) (X:=ℕ × ℕ × Ordinary.Answer)
    have y := v.snd.fst.lt (v.fst.inc (.num 1))
    refine (((t.pull (Subtype.val : J → I)).pair k).thenFixed (y.pair v.snd.snd) u).congr ?_
    intro i
    have e : decide (0 < ((a i).bloom (b i)).r) = true := i.property
    unfold Board.go
    dsimp only
    rw [ite_eq_left e]
    exact Prod.ext (by simp [q]) rfl
  let J := {i // d i ≠ true}
  have u : Budget (fun i : J => T i) := fun i => h i
  have e := Fixed.bit (F:=F) (X:=Grid F × Board) false
  refine ((e.pair (e.empty.pair e.empty)).paid _ u).congr ?_
  intro i
  have e : decide (0 < ((a i).bloom (b i)).r) ≠ true := i.property
  unfold Board.go
  dsimp only
  rw [ite_eq_right e]

end NR53.Packing
