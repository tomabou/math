import FastLDMI.Global.Raw.Witness
import FastLDMI.Audit.History.Dispatch

/-! # The domains of the price-changing calls

These witnesses are attached to command inputs in a proof. The extra
relation is never tested by the executing code. Its projection will give
the original log, including the original prices, tags and clocks.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Global
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {t m i n u p α β γ : ℕ} {I K X : Type}
    {E : Engine t m I K X} {C : Dynamic.Cache t m X}
    {x : Node t m X} [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

inductive Domain (E : Engine t m I K X) (C : Dynamic.Cache t m X) :
    Node t m X → Request (Fin t) (Fin m) → Prop where
  | quiet {x q} (off : History.active q = false) : Domain E C x q
  | watch {x A b z} (normal : E.Normal x A b) (on : C.active z x)
      (ht : C.height x ≤ E.peak) (high : z.high = true)
      (room : 128*E.data.M < (E.live x).card)
      (blank : ∀ i, ((E.face x).marks i).seen = none) :
      Domain E C x .watch
  | release {x A b z} (normal : E.Normal x A b) (on : C.active z x)
      (ht : C.height x ≤ E.peak) :
      Domain E C x .release
  | batch {x A b z} (normal : E.Normal x A b) (on : C.active z x)
      (ht : C.height x ≤ E.peak) (high : z.high = true)
      (room : 128*E.data.M < (E.live x).card)
      (seen : Chart.Seen (E.face x).marks (E.face x).origin) :
      Domain E C x .batch
  | consume {x A b z} (normal : E.Normal x A b) (on : C.active z x)
      (ht : C.height x ≤ E.peak) (low : z.high = false) :
      Domain E C x (.consume z.marked)
  | prepare {x A b z L} (normal : E.Normal x A b) (on : C.active z x)
      (ht : C.height x ≤ E.peak) (low : z.high = false) (cap : z.cap = some L)
      (pos : 0 < L) (stop : (E.face x).chart.stopped) :
      Domain E C x (.prepare L)
  | raise {x A b z P d} (good : E.Good x A b) (on : C.ready z x)
      (ht : C.height x ≤ E.peak) (ask : Query E.data x.tree (E.face x) P false z.cap)
      (width : x.tree.Width (E.face x).chart P false (x.tree.limit z.cap (List.finRange m)) d)
      (unit : z.high = true → z.cap = some 1) :
      Domain E C x (Engine.upCommand x P false d)
  | advance {x A b P d} (good : E.Good x A b) (clean : C.clear x)
      (ht : C.height x ≤ E.peak) (ask : Query E.data x.tree (E.face x) P true none)
      (picked : C.picked x P)
      (width : x.tree.Width (E.face x).chart P true (x.tree.limit none (List.finRange m)) d) :
      Domain E C x (Engine.upCommand x P true d)
  | maximum {x A b} (good : E.Good x A b) (clean : C.clear x) (ht : C.height x ≤ E.peak) :
      Domain E C x .maximum

def pin (E : Engine t m I K X) (C : Dynamic.Cache t m X) : Engine t m I K X :=
  {E with op := fun i y p => E.op i y p ∧ Domain E C ⟨i.1.1,i.2⟩ i.1.2}

theorem pin_deterministic (d : Numeric.Deterministic E.op) : Numeric.Deterministic (pin E C).op :=
  fun a b => d a.1 b.1

theorem restore (d : (pin E C).Good x A b) : E.Good x A b :=
  ⟨d.stored,d.valid⟩

theorem restore_norm (d : (pin E C).Normal x A b) : E.Normal x A b :=
  ⟨restore d.toGood,d.positive,d.reduced⟩


end
end FastLDMI.Audit.Mass
