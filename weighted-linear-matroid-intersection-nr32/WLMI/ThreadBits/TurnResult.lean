import WLMI.ThreadBits.SparseRound

/-! # Exit invariants of typed repetitions and fallbacks -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.Model WLMI.PivotBits.Near WLMI.Gauss
variable {K X Y W Z U : Type} [Field K] [DecidableEq K] {n m : ℕ}

theorem heldRun (f : Y → (Y ⊕ Z) × ℕ) (P : ℕ → Y → Prop) (Q : Z → Prop)
    (s : Y) (hi : P n s)
    (hs : ∀ i, i < n → ∀ y, P (i+1) y → Sum.elim (P i) Q (f y).1)
    {z : Z} (he : (loopRun f n s).1 = some z) : Q z := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    have h := hs n (Nat.lt_succ_self _) s hi
    cases ht : (f s).1 with
    | inl y =>
      rw [ht] at h
      simp only [loopRun,ht,addCost] at he
      exact ih y h (fun i hi => hs i (by omega)) he
    | inr t =>
      rw [ht] at h
      simp only [loopRun,ht,addCost,Option.some.injEq] at he
      subst t
      exact h

theorem heldRound (a : Cmd K (X × W) Y) (f : Cmd K (X × Y) (Y ⊕ Z))
    (x : X × W) (P : ℕ → Y → Prop) (Q : Z → Prop) (hi : P n (a.run x).1)
    (hs : ∀ i, i < n → ∀ y, P (i+1) y → Sum.elim (P i) Q (f.run (x.1,y)).1)
    {z : Z} (he : ((Cmd.repeatUntil n a
      (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) f)).run x).1 = some z) :
    Q z := by
  simp only [Cmd.run,addCost] at he
  refine heldRun _ P Q _ hi ?_ he
  exact fun i h y => hs i h y

theorem heldOption (a : Cmd K X (Option Z)) (g : Cmd K X U) (u : Cmd K Z U)
    (x : X) (P : U → Prop) (hg : P (g.run x).1)
    (hu : ∀ z, (a.run x).1 = some z → P (u.run z).1) :
    P ((Cmd.option a g (.seq (.atom .snd) u)).run x).1 := by
  cases h : (a.run x).1 with
  | none => simp only [Cmd.run,h,addCost]; exact hg
  | some z => simp only [Cmd.run,h,addCost]; exact hu z h

theorem afterTrace {A D : Mat K n m} {k l : ℕ} {z : Delay.Store K n m k l}
    (hd : PivotBits.Trace D A) (hz : Delay.Active z A) (xs : List (Fin n × Fin m)) :
    PivotBits.Trace D (Matrix.of (simulate z xs).1.out) := by
  induction xs generalizing z A with
  | nil =>
    have h : z.1.out = A := hz.left
    change PivotBits.Trace D (Matrix.of z.1.out)
    rw [h]
    exact hd
  | cons p xs ih => exact ih (hd.total p.1 p.2) (hz.next p.1 p.2)

theorem outputTrace {A : Mat K n m} {k l c : ℕ} {z : Delay.Store K n m k l}
    (hk : 0 < k) (hl : 0 < l)
    (hz : Advance (Delay.start hk hl A) z c) :
    PivotBits.Trace A (Matrix.of z.1.out) := by
  obtain ⟨xs,_,rfl⟩ := hz
  exact afterTrace .start (Delay.start_active hk hl A) xs

end WLMI.ThreadBits
end
