import NR15.Flag.PanelFee

/-! Accumulate all order-lane products by successive doubling.
Each iteration reuses the previous coefficient table and the same
list of persistent targets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}


def pile (x : Input F) (m : ℕ) : ℕ × Grid F :=
  (2^m,grid (0:F) (rows x.1) (cols x.1) (orderSum x m))

theorem grid_same {s t : ℕ} {u v : ℕ → ℕ → F}
    (e : ∀ i < s, ∀ j < t, u i j = v i j) :
    grid (0:F) s t u = grid (0:F) s t v := by
  ext i j
  rw [grid,grid]
  by_cases a : i < s
  · rw [tab_in _ _ a,tab_in _ _ a]
    by_cases b : j < t
    · rw [tab_in _ _ b,tab_in _ _ b,e _ a _ b]
    rw [tab_out _ _ (le_of_not_gt b),tab_out _ _ (le_of_not_gt b)]
  rw [tab_out _ _ (le_of_not_gt a),tab_out _ _ (le_of_not_gt a)]

theorem pile_zero (x : Input F) : pile x 0 = (1,fun _ _ => (0:F)) := by
  apply Prod.ext
  · exact pow_zero _
  ext i j
  by_cases b : i < rows x.1 <;> simp [pile,grid,tab,b,orderSum]

theorem pile_step (x : Input F) (m : ℕ) :
    ((pile x m).1*2, grid (0:F) (rows x.1) (cols x.1)
      (fun i j => (pile x m).2 i j + result (ordered x (pile x m).1) i j)) = pile x (m+1) := by
  apply Prod.ext
  · exact (pow_succ _ _).symm
  apply grid_same
  intro i a j b
  simp only [pile,grid,tab_in _ _ a,tab_in _ _ b,orderSum,sum_range_succ]

variable {x : ι → Input F} {n c p m : ι → ℕ}
    (d : 0 < δ) (u : ∀ i, Valid (x i) (n i) (c i) (p i))

abbrev Step (F : Type) := ((Input F × ℕ) × ℕ × Grid F) × Grid F

include d u in
theorem paid_step :
    Paid F (fun i => ((x i,m i),pile (x i) (m i)))
      (fun i => pile (x i) (m i+1)) (fun i => charge δ (x i) (n i) (c i) (p i)) := by
  let D := fun i => charge δ (x i) (n i) (c i) (p i)
  let a := fun i => ((x i,m i),pile (x i) (m i))
  have t : Budget D := fun i => (u i).floor
  have r := Paid.input (F:=F) (a:=a) (T:=D)
  have z := r.pair ((r.fst.fst.pair r.snd.fst).seq
    (paid_order d u (k:=fun i => 2 ^ m i) (fun _ => by positivity)))
  let v := fun s : (Step F × ℕ) × ℕ =>
    s.1.1.1.2.2 s.1.2 s.2 + s.1.1.2 s.1.2 s.2
  have h := Fixed.grid (show Fixed F (fun y : Step F => rows y.1.1.1.1) by circuit)
    (show Fixed F (fun y : Step F => cols y.1.1.1.1) by circuit)
    (Fixed.lit 0) (show Fixed F v by unfold v; circuit)
    (fun i => (a i,result (ordered (x i) (2^m i)))) t (fun i => (u i).dimensions d)
  exact ((r.thenFixed (Fixed.var.snd.fst.times (Fixed.num 2)) t).pair (z.seq h)).congr
    (fun i => pile_step _ _)

end NR15.Flag.Replay
