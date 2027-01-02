import NR15.Root.Demand

/-! Filtering explicitly supplied neighborhoods. This version is
used for low-degree trials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Stack
open NR53 NR15.Run Finset
variable {F I X Y : Type} [Field F] [DecidableEq F] [DecidableEq I]
  {i j : I} {S T : Finset I} {e : I → ℕ} {x y : Stack}

def takeIf (p : ℕ → Bool) (x : Stack) :=
  scan zero (fun j a => if p (x.2 j) then push a (x.2 j) else a)

theorem take_len (p : ℕ → Bool) (x : Stack) (n : ℕ) :
    (takeIf p x n).1 ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [takeIf,scan,push] at *
    split <;> (try dsimp) <;> omega

theorem contents (p : ℕ → Bool) (x : Stack) (n : ℕ) :
    (range (takeIf p x n).1).image (takeIf p x n).2 =
      ((range n).image x.2).filter (fun i => p i = true) := by
  induction n with
  | zero => simp [takeIf,zero,scan]
  | succ n ih =>
    have h : takeIf p x (n+1) = if p (x.2 n) then push (takeIf p x n) (x.2 n)
        else takeIf p x n := rfl
    rw [h,range_add_one,image_insert,filter_insert]
    split
    · simp only [push,range_add_one,image_insert,store_same]
      congr 1
      refine Eq.trans (image_congr ?_) ih
      intro j t
      exact store_other _ _ (mem_range.mp t).ne
    exact ih

theorem Names.take (u : Names e x S) (p : ℕ → Bool) :
    Names e (takeIf p x x.1) (S.filter fun i => p (e i) = true) := by
  unfold Names at *
  rw [contents,u]
  ext i
  simp [mem_image]
  grind

theorem paid_take {ι : Type*} {T : ι → ℝ} (a : ι → X) {p : X × ℕ → Bool}
    {x : X → Stack} (px : Fixed F x) (pp : Fixed F p)
    (b : Budget T) (w : ∀ i, ((x (a i)).1:ℝ) ≤ T i) :
    Paid F a (fun i => takeIf (fun j => p (a i,j)) (x (a i)) (x (a i)).1) T := by
  let f := fun v : (X × ℕ) × Stack =>
    if p (v.1.1,(x v.1.1).2 v.1.2) then push v.2 ((x v.1.1).2 v.1.2) else v.2
  have y := Fixed.var (F:=F) (X:=(X × ℕ) × Stack)
  have u := y.fst.fst.seq px
  have j := u.snd.get y.fst.snd
  have z : Fixed F f := ((y.fst.fst.pair j).seq pp).branch
    ((y.snd.pair j).seq (show Fixed F (fun v : Stack × ℕ => push v.1 v.2) by circuit)) y.snd
  exact payScan px.fst (show Fixed F (fun _ : X => zero) by circuit) z b w

end NR15.Root.DNS.Stack
