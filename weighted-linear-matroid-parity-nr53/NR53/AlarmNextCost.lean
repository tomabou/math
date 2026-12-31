import NR53.AlarmAction

/-! A continuation has one paid call to the blocking test on the selected pair. Nonpositive proposals never invoke that test. No table of precomputed answers is assumed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}
variable {u : X → Plan} {z : X → Banks} {e : X → Addr} {a b : X → Ticket}
  {A : Type} {r : X → Twin A} {v : X → A}
variable {k₁ : X → Ticket} {f₂ : X → Result} {r₂ : X → Record} {R : I → Addr → Bool}

theorem fixed_decision (v D : ℤ) (q : Bool) :
    (if decide (v ≤ 0) then D else if q then v else D) = tighten D v q := by
  by_cases r : v ≤ 0 <;> simp [tighten,r]

attribute [local irreducible] discard winning point
theorem limit_paid (l : Fixed F u) (g : Fixed F z) (s : Fixed F p₁)
    (w : ∀ i, Fits (u (x i)) (T i))
    (gate : Paid F x (fun i => R i (point (u (x i)) (z (x i)))) T) :
    Paid F x (fun i => limit (u (x i)) (z (x i)) (p₁ (x i)) (R i)) T := by
  have b : Budget T := fun i => (w i).one
  have a := (chosen_paid l g w).snd.snd.fst
  have e := a.thenFixed (Fixed.var.le (Fixed.int 0)) b
  have p := Fixed.var (F:=F) (X:=Bool × ℤ × ℤ)
  have y := (gate.pair (a.pair (s.paid x b))).thenFixed
    (p.fst.branch p.snd.fst p.snd.snd) b
  apply (Paid.choose (b:=fun i => p₁ (x i)) (d:=fun i =>
      if R i (point (u (x i)) (z (x i))) then
        (winning (u (x i)) (z (x i))).2.1 else p₁ (x i)) b e ((s.paid x b).pull Subtype.val) (y.pull Subtype.val)).congr
  intro i
  exact fixed_decision (winning (u (x i)) (z (x i))).2.1 (p₁ (x i))
    (R i (point (u (x i)) (z (x i))))

theorem discard_point_paid (l : Fixed F u) (g : Fixed F z)
    (t : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => discard (u (x i)) (z (x i)) (point (u (x i)) (z (x i)))) T := by
  have p := Fixed.var (F:=F) (X:=X × Addr)
  refine (Paid.input.pair (point_paid l g w)).seq ?_
  exact discard_paid (p.fst.seq l) (p.fst.seq g) p.snd t w

end NR53.Alarm
