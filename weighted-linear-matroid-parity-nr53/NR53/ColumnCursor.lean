import NR53.FirstNonzero
import NR53.BufferedRead
import NR53.GuardTrace

/-! A cursor skips exactly the additional initial zeroes. Its
trace includes the final guard, whether the column is live or zero. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}
variable [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ} {s : ℝ}

abbrev Cursor (F : Type) := Panel F × ℕ × ℕ × ℕ

def skipping (z : Cursor F) :=
  decide (z.2.2.2 < z.2.1) && decide (atEntry z.1 z.2.2.2 z.2.2.1 = 0)

def skip (z : Cursor F) : Cursor F := (z.1,z.2.1,z.2.2.1,z.2.2.2+1)

def turnTime (z : Cursor F) := ((z.1.1:ℝ)+1)

omit [Field F] [DecidableEq F] in
theorem turn_budget : Budget (@turnTime F) := by intro i; simp [turnTime]

theorem skip_trace (m : Panel F) (r j a n : ℕ) (e : a+n = lead r (column m j)) :
    Guard.Trace skipping skip (m,r,j,a) n (m,r,j,lead r (column m j)) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.add_zero] at e
    subst a
    apply Guard.Trace.halt
    by_cases u : lead r (column m j) < r
    · have q : atEntry m (lead r (column m j)) j ≠ 0 := lead_hit u
      simp [skipping,q]
    · simp [skipping,u]
  | succ n ih =>
    have b : a < lead r (column m j) := by omega
    have l : a < r := b.trans_le (lead_bound r _)
    have q : atEntry m a j = 0 := before (f := column m j) b
    exact .more (by simp [skipping,l,q]) (ih (a+1) (by omega))

theorem paid_test : Paid F (@id (Cursor F)) skipping turnTime := by
  have u := Paid.input (F := F) (a := @id (Cursor F)) (T := turnTime)
  have c := u.snd.snd
  have g := read_entry u.fst c.snd c.fst turn_budget (fun _ =>
    le_add_of_nonneg_right zero_le_one)
  have v := Fixed.var (F := F) (X := (ℕ × ℕ) × F)
  exact ((c.snd.pair u.snd.fst).pair g).thenFixed
    ((v.fst.fst.lt v.fst.snd).both v.snd.isZero) turn_budget

theorem paid_lead (m : I → Panel F) (r j a : I → ℕ)
    (le : ∀ i, a i ≤ lead (r i) (column (m i) (j i))) :
    Paid F (fun i => (m i,r i,j i,a i)) (fun i => lead (r i) (column (m i) (j i)))
      (fun i => (((lead (r i) (column (m i) (j i))-a i:ℕ):ℝ)+1)*((m i).1+1:ℝ)) := by
  let v := fun i => lead (r i) (column (m i) (j i))
  let z : I → Cursor F := fun i => (m i,r i,j i,a i)
  have w := Fixed.var (F := F) (X := Cursor F)
  have g : Paid F id skip turnTime := (w.fst.pair (w.snd.fst.pair
    (w.snd.snd.fst.pair (w.snd.snd.snd.inc (.num 1))))).paid id turn_budget
  have c := Guard.trace_paid (b := @skip F) turn_budget (fun _ => rfl) (paid_test (F := F)) g
    z (fun i => (m i,r i,j i,v i)) (fun i => v i - a i) r
    (fun i => skip_trace _ _ _ _ _ (Nat.add_sub_of_le (le i)))
    (fun i => (Nat.sub_le _ _).trans (lead_bound _ _))
  exact (Paid.input.pair Paid.input.snd.fst).seq c.snd.snd.snd

end NR53.Buffered
