import NR53.StackRunRanges

/-! Recover the current pivot, fee and stack header without reconstructing the intermediate frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

variable {v : Ranges}

def last (q : Cache F) (i : ℕ) := q.2 q.1.1.2.1.1 i
def heads (q : Cache F) := tab 0 q.1.1.1.width (fun i => (last q i).1.1)
def fees (q : Cache F) := tab (0:ℤ) q.1.1.1.width (fun i => (last q i).1.2)

theorem Good.heads_eq (g : Good x v) : heads (cache x v) = x.heads := by
  funext i
  change tab 0 x.width (fun i => (sample x v v.1.1 i).1.1) i = tab 0 x.width (fun i => (x.line i).1) i
  by_cases h : i < x.width
  · rw [tab_in _ _ h,tab_in _ _ h,g.final_state h,File.line,tab_in _ _ h];rfl
  rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

theorem Good.fees_eq (g : Good x v) : fees (cache x v) = x.fees := by
  funext i
  change tab (0:ℤ) x.width (fun i => (sample x v v.1.1 i).1.2) i =
    tab 0 x.width (fun i => (x.line i).2.1) i
  by_cases h : i < x.width
  · rw [tab_in _ _ h,tab_in _ _ h,g.final_state h,File.line,tab_in _ _ h];rfl
  rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

def pile (q : Cache F) (i : ℕ) : Pile F :=
  if i < q.1.1.1.width then (cell q i).2.2 else blankPile F

theorem Good.pile_eq (g : Good x v) : pile (cache x v) = x.towers := by
  funext i
  by_cases h : i < x.width
  · rw [pile,ite_eq_left (show i < (cache x v).1.1.1.width from h),g.cell_value h,
      File.towers,tab_in _ _ h,File.line,tab_in _ _ h]
  rw [pile,ite_eq_right (show ¬i < (cache x v).1.1.1.width from h),
    File.towers,tab_out _ _ (le_of_not_gt h)]

theorem paid_headers (a : ι → Cache F) (b : Budget T)
    (e : ∀ i, ((a i).1.1.1.width:ℝ) ≤ T i) :
    Paid F a (fun i => (heads (a i),fees (a i))) T := by
  have v := Fixed.var (F:=F) (X:=Cache F)
  have y := Fixed.var (F:=F) (X:=Cache F × ℕ)
  have n := v.fst.fst.fst.seq fixed_width
  have w := (y.fst.snd.get y.fst.fst.fst.snd.fst.fst).get y.snd
  exact (n.payTab (.num 0) w.fst.fst a b e).pair (n.payTab (.int 0) w.fst.snd a b e)

end NR53.Branched.Refill.Fast
