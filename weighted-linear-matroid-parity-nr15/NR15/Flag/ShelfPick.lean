import NR15.Flag.ShelfPaid

/-! Select the continuing child, or a viable child of the first
slot of a chain. Neither case depends on the solver output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
   {w : X → Place F} {j : X → ℕ} {u : X → Station F}
   (b : Fixed F w) (d : Fixed F j) (l : Fixed F u)


include b d in
theorem fixed_owner : Fixed F (fun x => owner (w x) (j x)) :=
  Level.fixed_label b.fst.fst.fst d ((fixed_depth b).inc (Fixed.num 1))

theorem fixed_usable : Fixed F (fun v : Place F × ℕ => usable v.1 v.2) := by
  have q := Fixed.var (F:=F) (X:=Place F × ℕ)
  have g : Fixed F (fun v : Place F × ℕ => axisAt v.1 v.2) := by circuit
  have p : Fixed F (fun v : Place F × ℕ => pivot v.1) := by circuit
  exact ((g.pair p).pair (fixed_owner q.fst g)).seq
    (show Fixed F (fun z : (ℕ × ℕ) × ℕ =>
      decide (z.1.1 ≠ z.1.2) && decide (z.1.1 ≠ z.2)) by circuit)

theorem paid_select {a : ι → Place F} (t : Budget T)
    (r : ∀ i, ((Fold.core (lists (a i))).1:ℝ) ≤ T i) :
    Paid F a (select ∘ a) T := by
  have y : Paid F a (options ∘ a) T :=
    Fixed.enumerate (show Fixed F (fun r : Place F => (Fold.core (lists r)).1) by circuit)
      fixed_usable _ t r
  have c : Fixed F (fun z : Place F × Ids => axisAt z.1 (z.2.2 0)) := by circuit
  have p : Paid F a (first ∘ a) T := (Paid.input.pair y).thenFixed
    (fixed_owner Fixed.var.fst c) t
  exact (Paid.input.pair p).thenFixed
    (show Fixed F (fun z : Place F × ℕ =>
      if head z.1 = 0 then z.2 else Fold.headAt (dir z.1) (head z.1-1)) by circuit) t

end NR15.Flag.Ordered.Bottom
