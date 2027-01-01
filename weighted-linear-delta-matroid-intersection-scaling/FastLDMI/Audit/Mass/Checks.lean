import FastLDMI.Audit.Mass.Effect

/-! # The four lower postconditions at the same physical command

These fields are discharged in Supply for the concrete lower solver.
Keeping them in one proposition separates the induction over the command
tape from proofs about the internal margin loop and projection code.
-/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral Global Global.Covered
  Global.Action Pulse Numeric.Machine
noncomputable section

set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3900

variable {t m : ℕ} {K I : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {p : Global.Machine t m I K} {v : Vouchers} {k : Global.Prices}
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ} {z : Zone}
    {x : Global.Frame t m I K} {y : Global.State t m I K}
    {q : Request (Fin t) (Fin m)} {P : Finset (Fin m)} {d : Fin m → ℕ} {c j B : ℕ}
    {l : Dual.Limits}

structure Four (p : Global.Machine t m I K) (v : Vouchers) : Prop where
  maximum : ∀ {x : Global.Frame t m I K} {A b y c},
    (engine p).Good x A b → (cache p v).clear x →
    (engine p).call x .maximum y c → gauge y = gauge x.raw
  release : ∀ {x : Global.Frame t m I K} {A b y c z},
    (engine p).Normal x A b → (cache p v).active z x →
    (engine p).call x .release y c → gauge y = gauge x.raw
  consume : ∀ {x : Global.Frame t m I K} {A b y c z l B},
    (engine p).Normal x A b → (cache p v).active z x → z.high = false →
    (engine p).call x (.consume z.marked) y c →
    Dual.Frame l (engine p) x → History.Small l B →
    gauge y ≤ 2*gauge x.raw + 10 * (Fintype.card I : ℤ) * (B + 4 : ℤ)
  prepare : ∀ {x : Global.Frame t m I K} {A b y c z l B L},
    (engine p).Normal x A b → (cache p v).active z x → z.high = false →
    z.cap = some L → 0 < L → (engine p).call x (.prepare L) y c →
    Dual.Frame l (engine p) x → History.Small l B →
    gauge y ≤ 2*gauge x.raw + 10 * (Fintype.card I : ℤ) * (B + 4 : ℤ)

def Checks : Prop := ∀ {t m : ℕ} {K I : Type}
    [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {p : Global.Machine t m I K} {v : Vouchers} {k : Global.Prices},
    Installed p v k → Four p v


end
end FastLDMI.Audit.Mass
