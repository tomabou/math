import NR15.Root.Halt

/-! Only demanded components pay for cycle contractions. A sparse
layer may contain many untouched components which must cost nothing. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.World
open NR53 NR15.Run NR15.Run.Forest Finset Trail
variable {I : Type} [Fintype I] [DecidableEq I] {e : I → ℕ}
  {k l u m : ℕ} {r : Mem ℕ} {w : World} {g : Report}

def Loaded (w : World) :=
  ∀ i < level w, i+1 < level w ∨ goal w ≠ 0 → 0 < (w.1.2 (w.2.1.1.2 i)).2.2.1

theorem init_loaded (x : Desk) (z : Stack) : Loaded (init x z) :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem launch_loaded (n : level w = 0) (k : ℕ) : Loaded (launch w k) := by
  intro i h d
  change i+1 < level w+1 ∨ 0 ≠ 0 at d
  omega

theorem Loaded.retire (v : Loaded w) : Loaded w.retire := by
  intro i h _
  change i < level w-1 at h
  exact v i (by omega) (Or.inl (by omega))

theorem Loaded.replace (v : Loaded w) (c : Clean e r w.2.1) (y : Cell) :
    Loaded (World.replace w y) := by
  intro i h d
  change i+1 < level w ∨ 0 ≠ 0 at d
  have b : i+1 < level w := d.resolve_right (by simp)
  have a := v i h (Or.inl b)
  unfold level at b
  have g : w.2.1.1.2 i ≠ front w := c.neq (l:=w.2.1.1.1-1) (by omega) (by omega) (by omega)
  simpa [World.replace,Desk.edit,store_other _ _ g] using a

theorem Loaded.all (v : Loaded w) (d : 0 < (waiting w).1) (i : ℕ)
    (h : i < level w) : 0 < (w.1.2 (w.2.1.1.2 i)).2.2.1 := by
  by_cases b : i+1 < level w
  · exact v i h (Or.inl b)
  rw [show i = level w - 1 by omega]
  exact d

theorem Loaded.visit (v : Loaded w) (c : Clean e r w.2.1) (k : ℕ)
    (d : 0 < (waiting w).1) : Loaded (World.visit w k) := by
  unfold World.visit
  split
  · exact v.replace c _
  split
  · exact v.replace c _
  split
  · intro i _ h
    change i+1 < level w+1 ∨ 0 ≠ 0 at h
    have b : i < level w := by omega
    change 0 < (w.1.2 ((w.2.1.up k).1.2 i)).2.2.1
    rw [up_low _ _ b]
    exact v.all d i b
  exact fun i h _ => v.all d i h

theorem Loaded.both (v : Loaded w) (d : goal w ≠ 0) (n : 2 ≤ level w)
    (p : Endpoints w.2.1 k l) : 0 < (w.1.2 k).2.2.1 := by
  rcases p.side with h|h <;> rw [h]
  · exact v (level w-1) (by omega) (Or.inr d)
  exact v (level w-1-1) (by omega) (Or.inr d)

theorem Loaded.splice (v : Loaded w) (c : Clean e r w.2.1) (d : goal w ≠ 0)
    (n : 2 ≤ level w) (p : Endpoints w.2.1 k l) (g : Report) :
    Loaded (World.splice w k l g) := by
  intro i h _
  change i < (w.2.1.fold k).1.1 at h
  rw [fold_len] at h
  change 0 < ((Desk.weld w.1 k l g).2 ((w.2.1.fold k).1.2 i)).2.2.1
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with u|u
  · rw [fold_low _ _ u]
    simpa [Desk.weld,store_other _ _ (p.earlier c u)] using
      v i (by unfold level; omega) (Or.inr d)
  rw [show i = (w.2.1.fold k).1.1 - 1 by rw [fold_len]; omega]
  change 0 < ((Desk.weld w.1 k l g).2 (w.2.1.fold k).1.top).2.2.1
  rw [fold_top]
  simp only [Desk.weld,store_same,Cell.comb_len]
  have m := v.both d n p
  omega

end NR15.Root.DNS.World
