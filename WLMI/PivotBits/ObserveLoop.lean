import WLMI.PivotBits.ObserveNear

/-! # Composing elapsed-time bounds through arbitrary unsuccessful loops -/
noncomputable section
namespace WLMI.PivotBits.Near
open WLMI.Delay WLMI.Model WLMI.Layer
variable {K X Y : Type} [Field K] [DecidableEq K] {r n k l m : ℕ}

def view (p : X → Store K r n k l) (q : Y → Store K r n k l) :=
  Sum.elim p q

theorem loop (f : X → (X ⊕ Y) × ℕ)
    (p : X → Store K r n k l) (q : Y → Store K r n k l)
    (hf : ∀ x, Advance (p x) (view p q (f x).1) (f x).2)
    {x : X} {y : Y} (he : (loopRun f m x).1 = Option.some y) :
    Advance (p x) (q y) (loopRun f m x).2 := by
  induction m generalizing x with
  | zero => contradiction
  | succ m ih =>
    have hs := hf x
    cases h : (f x).1 with
    | inl z =>
      rw [h] at hs
      simp only [loopRun,addCost,h] at he ⊢
      exact (hs.mono (Nat.le_add_right _ 3)).trans (ih he)
    | inr z =>
      rw [h] at hs
      simp only [loopRun,addCost,h] at he ⊢
      cases he
      exact hs.mono (by omega)

theorem roundTrip {U Z : Type} {m : ℕ} (init : Cmd K U X) (step : Cmd K (U × X) (X ⊕ Y))
    (fallback : Cmd K U Z) (done : Cmd K (U × Y) Z)
    (p : X → Store K r n k l) (q : Y → Store K r n k l)
    (a : U → Store K r n k l) (b : Z → Store K r n k l)
    (hi : ∀ u, p (init.run u).1 = a u)
    (hs : ∀ u x, Advance (p x) (view p q (step.run (u,x)).1) (step.run (u,x)).2)
    (hf : ∀ u, b (fallback.run u).1 = a u)
    (hd : ∀ u y, b (done.run (u,y)).1 = q y)
    (u : U) :
    let out := (Cmd.option (Cmd.repeatUntil m init step) fallback done).run u
    Advance (a u) (b out.1) out.2 := by
  let f := fun x => step.run (u,x)
  simp only [Cmd.run,addCost]
  cases he : (loopRun (fun x => step.run (u,x)) m (init.run u).1).1 with
  | none =>
    dsimp only
    rw [hf]
    exact Advance.refl _ _
  | some y =>
    dsimp only
    rw [hd,← hi]
    exact (loop f p q (hs u) he).mono (by dsimp only [f]; omega)

theorem preprocess {A B C : Type} {d k : ℕ} {f : A → B} (ask : Build K f d)
    (p : Cmd K B C) (a : A → Store K r n k l) (c : C → Store K r n k l) (x : A)
    (hp : Advance (a x) (c (p.run (f x)).1) (p.run (f x)).2) :
    let q := (Cmd.seq ask.program p).run x
    Advance (a x) (c q.1) q.2 := by
  simp only [Cmd.run,addCost,(ask.spec x).1]
  exact hp.mono (Nat.le_add_left ..)

/-- Factor the supplied commands out of the loop proof. This avoids reducing
the syntax of the whole search when checking its command overhead. -/
theorem indexed {A U Z : Type} {d k c : ℕ} (m : ℕ)
    {f : A × U → X} {g : Y → Z} (init : Build K f d) (step : Cmd K (A × X) (X ⊕ Y))
    (fallback : Cmd K (A × U) Z) (done : Build K g c)
    (p : X → Store K r n k l) (q : Y → Store K r n k l)
    (a : U → Store K r n k l) (b : Z → Store K r n k l)
    (hi : ∀ u, p (f u) = a u.2)
    (hs : ∀ u, Advance (p u.2) (view p q (step.run u).1) (step.run u).2)
    (hf : ∀ x, b (fallback.run x).1 = a x.2)
    (hd : ∀ y, b (g y) = q y) (x : A × U) :
    let loop := Cmd.repeatUntil m init.program
      (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) step)
    let out := (Cmd.option loop fallback (.seq (.atom .snd) done.program)).run x
    Advance (a x.2) (b out.1) out.2 := by
  apply roundTrip (m:=m) init.program
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) step)
    fallback (.seq (.atom .snd) done.program) p q (fun u => a u.2) b
  · intro u; rw [(init.spec u).1]; exact hi u
  · intro u y
    simp only [Cmd.run,addCost]
    exact (hs (u.1,y)).mono (Nat.le_add_left ..)
  · exact hf
  · intro u y
    simp only [Cmd.run,addCost,(done.spec y).1]
    exact hd y

end WLMI.PivotBits.Near
