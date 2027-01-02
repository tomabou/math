import NR15.Flag.PanelScan

/-! The accumulation loop charges each scale once, independently
of the sizes of all other tasks in the same call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}


variable {x : ι → Input F} {n c p m : ι → ℕ}
    (d : 0 < δ) (u : ∀ i, Valid (x i) (n i) (c i) (p i))

def amount (δ : ℝ) (x : Input F) (n c p m : ℕ) :=
  (m+1:ℝ) * charge δ x n c p

theorem Valid.more {m n c p : ℕ} {x : Input F} (u : Valid x n c p) :
    charge δ x n c p ≤ amount δ x n c p m :=
  le_mul_of_one_le_left (zero_le_one.trans u.floor) (by simp)

include d u
theorem paid_pile :
    Paid F (fun i => (x i,m i))
      (fun i => (pile (x i) (m i+1)).2) (fun i => amount δ (x i) (n i) (c i) (p i) (m i)) := by
  let T := fun i => amount δ (x i) (n i) (c i) (p i) (m i)
  let U := fun i => charge δ (x i) (n i) (c i) (p i)
  have t : Budget T := fun i => (u i).floor.trans (u i).more
  have b : Budget U := fun i => (u i).floor
  let l := fun i => m i + 1
  let a := fun i => (x i,m i)
  have h := Paid.input (F:=F) (a:=a) (T:=T)
  refine Paid.snd (Paid.loop (n:=l) (s:=fun i => pile (x i)) t b 1 ?_ ?_ ?_ ?_)
  · intro i; simp [l,U,amount]
  · exact h.thenFixed (Fixed.var.snd.inc (Fixed.num 1)) t
  · exact ((show Fixed F (fun _ : Input F × ℕ =>
      (1,fun _ _ : ℕ => (0:F))) by circuit).paid a t).congr (fun i => (pile_zero _).symm)

  let w := fun j : Tick l => ((a j.1,j.2.val),pile (x j.1) j.2.val)
  have v := Paid.input (F:=F) (a:=w) (T:=fun j => U j.1)
  exact ((v.fst.fst.fst.pair v.fst.snd).pair v.snd).seq
    (paid_step (m:=fun j : Tick l => j.2.val) d (fun j => u j.1))

end NR15.Flag.Replay
