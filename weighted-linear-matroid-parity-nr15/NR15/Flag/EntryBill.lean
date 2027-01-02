import NR15.Flag.EntryAllowance

/-! Pay for the arm table and for the physical placement of
the new cells. The caller supplies time bounds only as outputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open scoped Classical
open Pale
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ} {δ : ℝ}


variable {g : ι → TailJob F} {r : ι → ℕ}
  (d : 0 < δ) (c : ∀ i, Payment δ (g i) (r i) (T i))

include d c in
theorem paid_finish : Paid F g (finish ∘ g) T := by
  have t := funds d c
  have u : Paid F g (settle ∘ g) T := (paid_claims d c).seq (Slip.paid_plan t fun i =>
    (funded d c i).trans' (le_trans (Nat.cast_le.mpr (show (g i).1.1.1.2.2.1 ≤ counter (g i)
      from by unfold counter; omega)) (by push_cast; linarith)))
  have q := u.seq (Batch.paid t (fun i => (c i).usage))
  have f := Fixed.var (F:=F) (X:=TailJob F)
  have l : Fixed F (fun g : TailJob F => (Fold.body (lists (g.1.1.1.1,g.1.1.1.2.1)),
      pivot (g.1.1.1.1,g.1.1.1.2.1),Level.count (Fold.Panel.cabinet g.1.1.1.1))) := by circuit
  have a : Paid F g (colors ∘ g) T := (l.paid g t).pair q.fst.fst
  have y := a.seq (Palette.paid_remap t (fun i => (c i).body) (fun i => (c i).packet))
  have p := ((Fixed.num 2).times f.fst.fst.fst.snd.snd.fst).paid g t
  exact ((q.fst.fst.pair y).pair q.fst.snd).pair ((f.fst.snd.snd.fst.paid g t).pair (p.pair q.snd))

abbrev Demand (F : Type) := Job F × Ids × Grid F
def tailJob (w : Demand F) (B : Bundle.Block F) : TailJob F :=
  ((((w.1.1.1.1,w.1.1.1.2,w.2.1),w.1.1.2.1),B),w.2.2)
def Submit (J : Relay.Solver F) (δ : ℝ) (w : Demand F) (o : Outlet F) (t : ℝ) :=
  ∃ B r t₀, Invoke J w.1 B t₀ ∧ t₀ ≤ t ∧ Payment δ (tailJob w B) r t ∧ o = finish (tailJob w B)

include d in
theorem paid_submit (J : Relay.Solver F) : Bill F (Submit J δ) := by
  apply Bill.uniform
  intro I a b U h
  choose B r t₀ s p w e using h
  have t := funds d w
  have u := (Fixed.var.fst.paid a t).seq (((bill J).paid s).mono p)
  have z : Paid F a (fun i => tailJob (a i) (B i)) U :=
    (Paid.input.pair u).seq ((show Fixed F (fun a : Demand F × Bundle.Block F =>
      tailJob a.1 a.2) by circuit).paid _ t)
  rw [show b = _ from funext e]
  exact z.seq (paid_finish d w)

end NR15.Flag.Ordered.Bottom
