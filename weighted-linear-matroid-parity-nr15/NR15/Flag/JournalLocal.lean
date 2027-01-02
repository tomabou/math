import NR15.Flag.JournalCostRun
import NR15.Flag.BlockBatch

/-! The local procedure runs only the small circuit. On the forward
pass it records its residual outputs at fresh target names. On the
backward pass all small inputs are already present in the saved shadows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
variable {Q : Query F} {J : Ids}

abbrev Box (F : Type) := Query F × Ids × Grid F
def values (x : Box F) := Stack.spread x.2.1 (fun _ _ => (0:F))
  (fun j => Wires.evaluate (Query.plan x.1).1 (x.2.2 j))
def pivots (x : Box F) := Stack.spread x.2.1 (fun _ => (0:F))
  (fun j => x.2.2 j (Query.origin x.1))
def respond (x : Box F) (e : Bool) : Reply F :=
  ((values x,pivots x),if e then x.2.2 else Batch.run x)
def pack (a : Local F (Mem (Query F))) : Box F :=
  (a.1.1.1 (visit (depth a.2.1) a.1.1.2 a.1.2),probes a.2.1,a.2.2)
def answer : Program F (Mem (Query F)) := fun a => respond (pack a) a.1.1.2

theorem enumerated (q : j < J.1) : J.2 j ∈ support J :=
  mem_image_of_mem _ (mem_range.mpr q)

theorem at_row (p : j < J.1) :
    values (Q,J,G) (J.2 j) = Wires.evaluate (Query.plan Q).1 (G (J.2 j)) :=
  Stack.spread_on (enumerated p)
theorem at_pivot (p : j < J.1) :
    pivots (Q,J,G) (J.2 j) = G (J.2 j) (Query.origin Q) :=
  Stack.spread_on (enumerated p)
theorem at_reply (p : j < J.1) :
    (respond (Q,J,G) e).2 (J.2 j) =
      if e then G (J.2 j) else Query.run Q (G (J.2 j)) := by
  cases e
  · exact Batch.on (x:=(Q,J,G)) (enumerated p)
  rfl

end NR15.Flag.Journal
