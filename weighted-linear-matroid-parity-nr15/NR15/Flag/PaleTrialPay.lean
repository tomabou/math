import NR15.Flag.PaleTrial

/-! The two actual searches, with dynamic sparse arm numbers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR15.Root Finset NR15.Run
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {e : I → ℕ} {i j k : I}

namespace Trial
variable {ι : Type*} {X : Type} {T : ι → ℝ} {x : X → Trial F} {p : X → ℕ → Bool}

theorem paid_find (a : ι → X) (t : Budget T)
    (h : Fixed F x) (g : Fixed F (fun y : X × ℕ => p y.1 y.2))
    (w : ∀ i, ((x (a i)).1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => find (x (a i)) (p (a i))) T := by
  let u := Fixed.var (F:=F) (X:=X × ℕ)
  have c := u.fst.seq h
  have k := c.fst.fst.snd.get u.snd
  have q := (u.fst.pair k).seq g
  have l : Fixed F (fun y : X × ℕ => ((x y.1).1.2 ((x y.1).1.1.2 y.2):ℤ)) :=
    (c.fst.snd.get k).asInt
  exact ((h.fst.fst.snd.paid a t).pair (h.fst.fst.fst.argmax q l a t w)).thenFixed
    (Fixed.left.get Fixed.right) t

theorem paid_choose (a : ι → Trial F) (t : Budget T)
    (w : ∀ i, ((a i).1.1.1:ℝ) ≤ T i) : Paid F a (fun i => choose (a i)) T := by
  have first := paid_find (F:=F) (p:=starts) a t Fixed.var
    (by
      have h (x : Trial F) (i : ℕ) : starts x i =
          (decide (x.2.1 i ≠ 0) || decide (x.2.2 i ≠ 0)) := by
        apply Bool.eq_iff_iff.mpr
        simp [starts]
      have eq : (fun p : Trial F × ℕ => starts p.1 p.2) =
          (fun p => decide (p.1.2.1 p.2 ≠ 0) || decide (p.1.2.2 p.2 ≠ 0)) := funext fun p => h _ _
      rw [eq]
      exact (show Fixed F (fun p : Trial F × ℕ =>
        decide (p.1.2.1 p.2 ≠ 0) || decide (p.1.2.2 p.2 ≠ 0)) by circuit)) w
  have second := paid_find (x:=Prod.fst) (p:=fun z : Trial F × ℕ => next z.1 z.2)
    (fun i => (a i,find (a i) (starts (a i)))) t Fixed.left (by circuit) w
  exact first.pair ((Paid.input.pair first).seq second)
end Trial
end NR15.Flag.Ordered.Pale
